import SpinelSem.SpecSupport
import Proofs.Gen.Stock
import SpinelSem.ObjectLemmas
import SpinelSem.HeapLemmas

/-!
# lib/stock.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Stock.Code.<メソッド名>`）と、
それが評価器と一致すること（`Stock.Code.<メソッド名>_eq`）は `Proofs/Gen/Stock.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Stock

open SpinelSem SpinelSem.FromRuby

/-- **lib/stock.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Stock.program =
      { stdout := "1\n2\n360\n5\n2\n760\n280\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/



/-!
### ヒープに置いたオブジェクトを配列に入れて書き換える

`Stock` は `attr_accessor :qty` を持つので、オブジェクトはヒープに置かれる。`Product < Stock` は自分では書き換えないが、
initialize の `super(qty)` が `Stock` の initialize を呼び、そこで作りかけのオブジェクトがヒープに移るので、`Product` の
オブジェクトもヒープの番地 `r` を指す参照 `.ref "Product" r` になる。`qty`・`qty=` は親の `Stock` のメソッドを
`Product` の名前で写したもの。

`Shelf` は `@items` を initialize でしか代入しないので値のオブジェクトで、`@items` はヒープの番地 `a` の配列を指す。
配列の要素は品物への参照なので、`restock` が `item.qty = ...` で書き換えるのは、配列ではなく品物の番地のオブジェクト。

棚の中身は、品物の番地・単価・在庫の数の組のリスト `items` で表す（番地 `a` の配列が `refs items`、
各品物の番地に `ProdAt`）。同じ品物を2回入れると `restock` で2回足されるので、番地が重ならないこと（`Nodup`）を前提にする。

前提: Spinel モードでは、品物の数・単価・在庫の数・足す数の絶対値が 2^20 以下（`Small`）。
-/

/-- 3つのクラスを定義した後のメソッド表。 -/
abbrev ms : Methods :=
  Stock.«Shelf».methodsIn (Stock.«Product».methodsIn (Stock.«Stock».methodsIn []) ++ Stock.«Stock».methodsIn []) ++
  (Stock.«Product».methodsIn (Stock.«Stock».methodsIn []) ++ Stock.«Stock».methodsIn [])

/-- 品物（番地・単価・在庫の数）。 -/
abbrev Item := Nat × Int × Int

/-- ヒープの番地 `x.1` の品物の単価が `x.2.1`、在庫の数が `x.2.2`。 -/
def ProdAt (h : Heap) (x : Item) : Prop :=
  ∃ fs, fieldsGet h x.1 = some fs ∧ Env.lookup fs "@price" = .int x.2.1 ∧ Env.lookup fs "@qty" = .int x.2.2

/-- 棚の配列の要素（品物への参照）。 -/
def refs (items : List Item) : List Value := items.map fun x => .ref "Product" x.1

/-- 番地 `a` の配列を `@items` に持つ棚。 -/
def shelfVal (a : Nat) : Value := .obj "Shelf" [("@items", .ref "Array" a)]

/-- 在庫を `n` ずつ足した品物。 -/
def bump (n : Int) (x : Item) : Item := (x.1, x.2.1, x.2.2 + n)

/-- 在庫の金額の合計の仕様。 -/
def totalSpec (items : List Item) : Int := (items.map fun x => x.2.1 * x.2.2).sum

/-- Spinel モードでは、品物の数・単価・在庫の数・足す数の絶対値が 2^20 以下。 -/
def Small (m : IntMode) (items : List Item) (n : Int) : Prop :=
  m = .cruby ∨ (items.length ≤ 2 ^ 20 ∧ n.natAbs ≤ 2 ^ 20 ∧ ∀ x ∈ items, x.2.1.natAbs ≤ 2 ^ 20 ∧ x.2.2.natAbs ≤ 2 ^ 20)

theorem fits_natAbs {m : IntMode} {n : Int} (h : n.natAbs ≤ 2 ^ 63 - 1) : Fits m n :=
  fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)

theorem natAbs_mul_le {a b : Int} {A B : Nat} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) : (a * b).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

/-- 本体がインスタンス変数を読むだけのメソッド（`attr_reader` と、それを写したもの）を、ヒープのオブジェクトについて呼ぶ。 -/
theorem reader_ref {f x cls : String} {m : MethodDef} {k r : Nat} {fs : List (String × Value)} {c : Ctx} {st : St}
    (hf : ms.find? f = some m) (hp : m.params = [selfKey]) (hb : m.body = .ivar x) (hr : fieldsGet st.heap r = some fs) :
    table ms (k + 1) f [.ref cls r] c st = (.ok (Env.lookup fs x), st) := by
  refine table_call_pure { st with env := [(selfKey, .ref cls r)] } hf (by simp [hp]) ?_ rfl rfl (by rw [hb]; rfl)
  rw [hp, hb]
  simp only [List.zip_cons_cons, List.zip_nil_right, denote, ivar]
  exact ivarO_ref (st := { st with env := [(selfKey, .ref cls r)] }) rfl hr x

/-- **`item.qty`**（親の `Stock` の `attr_accessor` を写したもの）。 -/
theorem qty_read {k r : Nat} {fs : List (String × Value)} {c : Ctx} {st : St} (hr : fieldsGet st.heap r = some fs) :
    table ms (k + 1) (methodKey "Product" "qty") [.ref "Product" r] c st = (.ok (Env.lookup fs "@qty"), st) :=
  reader_ref (m := { ClassMember.toMethod "Stock" (.reader "qty") with name := methodKey "Product" "qty" })
    (by with_unfolding_all rfl) rfl rfl hr

/-- **`item.price`**。 -/
theorem price_read {k r : Nat} {fs : List (String × Value)} {c : Ctx} {st : St} (hr : fieldsGet st.heap r = some fs) :
    table ms (k + 1) (methodKey "Product" "price") [.ref "Product" r] c st = (.ok (Env.lookup fs "@price"), st) :=
  reader_ref (m := ClassMember.toMethod "Product" (.reader "price")) (by with_unfolding_all rfl) rfl rfl hr

/-- **`item.qty = v`**（親の `Stock` の `attr_accessor` を写したもの）: 番地 `r` のオブジェクトの `@qty` を書き換える。 -/
theorem qty_write {k r : Nat} {fs : List (String × Value)} {v : Value} {c : Ctx} {st : St} (hr : fieldsGet st.heap r = some fs) :
    table ms (k + 1) (methodKey "Product" "qty=") [.ref "Product" r, v] c st =
      (.ok v, st.setHeap r (.fields (Env.set fs "@qty" v))) := by
  refine (table_call (m := { ClassMember.toMethod "Stock" (.writer "qty") with name := methodKey "Product" "qty=" })
    (st2 := { st with env := [(selfKey, .ref "Product" r), (writerArg, v)], heap := st.heap.set r (.fields (Env.set fs "@qty" v)) })
    (by with_unfolding_all rfl) rfl ?_ (by with_unfolding_all rfl)).trans rfl
  have hc : curRef [(selfKey, Value.ref "Product" r), (writerArg, v)] = some r := rfl
  simp only [ClassMember.toMethod, denote, List.zip_cons_cons, List.zip_nil_right]
  rw [RubyM.bind_run, var_run]
  simp only [Env.lookup, List.lookup, bindO_ok, ivarSet]
  exact ivarSetO_ref (st := { st with env := [(selfKey, .ref "Product" r), (writerArg, v)] }) hc hr "@qty" v

/-- `Stock#initialize`（`super(qty)` で呼ばれる）: 作りかけのオブジェクトをヒープの末尾に移し、`@qty` を入れる。 -/
theorem stock_init_run (cls : String) (k : Nat) (q : Int) (c : Ctx) (st : St) :
    table ms (k + 1) "Stock#initialize" [.obj cls [], .int q] c st =
      (.ok (.ref cls st.heap.length), { st with heap := st.heap ++ [.fields [("@qty", .int q)]] }) := by
  refine (table_call (m := MethodDef.allocFirst "Stock" (ClassMember.toMethod "Stock" (.defn Stock.Stock.«initialize»)))
    (st2 := { st with env := [(ctorKey, .ref cls st.heap.length), ("qty", .int q)], heap := st.heap ++ [.fields [("@qty", .int q)]] })
    (by with_unfolding_all rfl) rfl ?_ (by with_unfolding_all rfl)).trans rfl
  have hinit : Stock.Stock.«initialize».name = "initialize" := rfl
  have hp : Stock.Stock.«initialize».params = ["qty"] := rfl
  simp only [ClassMember.toMethod, MethodDef.allocFirst, hinit, hp, ite_true, List.zip_cons_cons, List.zip_nil_right, denote_seq]
  simp [denote, rubym, dispatch, dispatchO, allocName, allocO, Stock.Stock.«initialize», ivarSet, ivarSetO, curRef, List.lookup,
    ctorKey, Env.set, Env.lookup, fieldsGet, St.setHeap, denoteArgs, bindO]

/-- **`Product.new(price, qty)`**: `super(qty)` が親の initialize でオブジェクトをヒープの末尾に移して `@qty` を入れ、
続けて `@price` を入れる。返り値はその番地への参照。 -/
theorem product_new (k : Nat) (p q : Int) (c : Ctx) (st : St) :
    newObj (table ms (k + 2)) "Product" [.int p, .int q] c st =
      (.ok (.ref "Product" st.heap.length), { st with heap := st.heap ++ [.fields [("@price", .int p), ("@qty", .int q)]] }) := by
  rw [newObj, show ctorName "Product" = "Product#initialize" from rfl]
  refine (table_call (m := ClassMember.toMethod "Product" (.defn Stock.Product.«initialize»))
    (st2 := St.mk [(ctorKey, .ref "Product" st.heap.length), ("price", .int p), ("qty", .int q)] st.out
      (st.heap ++ [.fields [("@price", .int p), ("@qty", .int q)]]) st.frames)
    (by with_unfolding_all rfl) rfl ?_ (by with_unfolding_all rfl)).trans rfl
  have hinit : Stock.Product.«initialize».name = "initialize" := rfl
  have hp : Stock.Product.«initialize».params = ["price", "qty"] := rfl
  simp only [ClassMember.toMethod, hinit, hp, ite_true, List.zip_cons_cons, List.zip_nil_right, denote_seq]
  rw [Stock.Code.Product.«initialize_eq»]
  simp only [Stock.Code.Product.«initialize», RubyM.bind_run, var_run, bindO_ok]
  simp only [Env.lookup, List.lookup, ctorKey, show ("qty" == "%ctor") = false from rfl,
    show ("qty" == "price") = false from rfl, beq_self_eq_true]
  rw [stock_init_run]
  simp [assign_run, bindO_ok, ivarSet, ivarSetO, curRef, List.lookup, Env.set, fieldsGet, St.setHeap, ctorKey]
  rfl

/-- 作った品物は `ProdAt` を満たす。 -/
theorem product_new_at (h : Heap) (p q : Int) : ProdAt (h ++ [.fields [("@price", .int p), ("@qty", .int q)]]) (h.length, p, q) :=
  ⟨_, fieldsGet_append_self _ _, rfl, rfl⟩

/-- **`Product#value`**: 単価 × 在庫の数。状態は変えない。 -/
theorem value_call (k : Nat) (x : Item) (c : Ctx) (st : St) (hx : ProdAt st.heap x) (hfit : Fits c.mode (x.2.1 * x.2.2)) :
    table ms (k + 2) (methodKey "Product" "value") [.ref "Product" x.1] c st = (.ok (.int (x.2.1 * x.2.2)), st) := by
  obtain ⟨fs, hf, hp, hq⟩ := hx
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, .ref "Product" x.1)] } := ⟨_, rfl⟩
  have hSh : S.heap = st.heap := by rw [hS]
  have hself : selfVal c S = (.ok (.ref "Product" x.1), S) := by simp [hS, selfVal, evalSelf, liftE, selfKey]
  refine table_call_pure S (m := ClassMember.toMethod "Product" (.defn Stock.Product.«value»)) (by with_unfolding_all rfl) rfl ?_
    (by rw [hS]) (by rw [hS]) (by with_unfolding_all rfl)
  have hS0 : ({ st with env := List.zip (ClassMember.toMethod "Product" (.defn Stock.Product.«value»)).params [.ref "Product" x.1] } : St) = S := by
    rw [hS]; rfl
  rw [hS0]
  show denote (table ms (k + 1)) Stock.Product.«value».body c S = _
  rw [Stock.Code.Product.«value_eq»]
  have hf' : fieldsGet S.heap x.1 = some fs := hSh ▸ hf
  simp only [Stock.Code.Product.«value», RubyM.bind_run, hself, bindO_ok,
    dispatch_ref (cls := "Product") (f := "price") _ x.1 (by simp) (by simp) (by simp),
    dispatch_ref (cls := "Product") (f := "qty") _ x.1 (by simp) (by simp) (by simp),
    price_read hf', qty_read hf', hp, hq, binop_int, evalBinOp_mul hfit, liftE_ok]

/-- **`Shelf#add(item)`**: 番地 `a` の配列の末尾に品物への参照を足し、足したあとの品物の数を返す。ほかの番地・出力・ローカル変数は変えない。 -/
theorem add_call (k : Nat) (a : Nat) (items : List Item) (x : Item) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (refs items)) :
    table ms (k + 1) (methodKey "Shelf" "add") [shelfVal a, .ref "Product" x.1] c st =
      (.ok (.int (items.length + 1)), st.setHeap a (.arr (refs (items ++ [x])))) := by
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, shelfVal a), ("item", .ref "Product" x.1)] } := ⟨_, rfl⟩
  have hSh : S.heap = st.heap := by rw [hS]
  have hcur : curFields S.env = some [("@items", .ref "Array" a)] := by
    rw [hS]; exact curFields_self _ _ (by simp [ctorKey, List.lookup])
  have hal := arrGet_lt ha
  have hpush := arr_push_run (mode := c.mode) (hSh.trans rfl) ha (.ref "Product" x.1)
  have hlen : arraySendO c.mode a "length" [] (S.setHeap a (.arr (refs items ++ [.ref "Product" x.1]))) =
      (.ok (.int (items.length + 1)), S.setHeap a (.arr (refs items ++ [.ref "Product" x.1]))) := by
    simp [arraySendO, St.setHeap, hSh, arrGet_set_self hal, refs]
  have hcur' : curFields (S.setHeap a (.arr (refs items ++ [.ref "Product" x.1]))).env = some [("@items", .ref "Array" a)] := hcur
  refine (table_call (m := ClassMember.toMethod "Shelf" (.defn Stock.Shelf.«add»)) (v := .int (items.length + 1))
    (st2 := S.setHeap a (.arr (refs items ++ [.ref "Product" x.1]))) (by with_unfolding_all rfl) rfl ?_ (by with_unfolding_all rfl)).trans ?_
  · have hS0 : ({ st with env := List.zip (ClassMember.toMethod "Shelf" (.defn Stock.Shelf.«add»)).params [shelfVal a, .ref "Product" x.1] } : St) = S := by
      rw [hS]; rfl
    rw [hS0]
    show denote (table ms k) Stock.Shelf.«add».body c S = _
    rw [Stock.Code.Shelf.«add_eq»]
    have hv : var "item" c S = (.ok (.ref "Product" x.1), S) := by rw [var_run, hS]; rfl
    simp only [Stock.Code.Shelf.«add», RubyM.bind_run, ivar_run_of _ hcur, ivar_run_of _ hcur', hv, bindO_ok,
      show Env.lookup [("@items", Value.ref "Array" a)] "@items" = .ref "Array" a from rfl, dispatch_array, hpush, hlen]
  · simp [St.setHeap, hS, refs]

theorem small_take {m : IntMode} {items : List Item} {n : Int} (hs : Small m items n) (i : Nat) : Small m (items.take i) n := by
  rcases hs with h | ⟨hl, hn, hx⟩
  · exact .inl h
  · exact .inr ⟨by simp; omega, hn, fun x hx' => hx x (List.mem_of_mem_take hx')⟩

/-- 各項の絶対値が `B` 以下なら、和の絶対値は 長さ × `B` 以下。 -/
theorem natAbs_sum_le (xs : List Int) (B : Nat) (h : ∀ x ∈ xs, x.natAbs ≤ B) : xs.sum.natAbs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    have := Int.natAbs_add_le x xs.sum
    rw [Nat.succ_mul]; omega

/-- 在庫の金額の合計は int64 に収まる。 -/
theorem fits_total {m : IntMode} {items : List Item} {n : Int} (hs : Small m items n) : Fits m (totalSpec items) := by
  rcases hs with h | ⟨hl, -, hx⟩
  · exact .inl h
  · refine fits_natAbs ?_
    have := natAbs_sum_le (items.map fun x => x.2.1 * x.2.2) (2 ^ 20 * 2 ^ 20) (by
      simp only [List.mem_map]
      rintro _ ⟨x, hx', rfl⟩
      exact natAbs_mul_le (hx x hx').1 (hx x hx').2)
    simp only [List.length_map] at this
    have := Nat.mul_le_mul_right (2 ^ 20 * 2 ^ 20) hl
    unfold totalSpec; omega

theorem totalSpec_take_succ (items : List Item) {i : Nat} (hi : i < items.length) :
    totalSpec (items.take (i + 1)) = totalSpec (items.take i) + items[i].2.1 * items[i].2.2 := by
  rw [totalSpec, totalSpec, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append]
  simp

/-- **`Shelf#total`**: 棚の品物の在庫の金額の合計。状態は変えない。 -/
theorem total_call (k : Nat) (a : Nat) (items : List Item) (n : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (refs items)) (hp : ∀ x ∈ items, ProdAt st.heap x)
    (hs : Small c.mode items n) (hfuel : items.length < c.fuel) :
    table ms (k + 4) (methodKey "Shelf" "total") [shelfVal a] c st = (.ok (.int (totalSpec items)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let S : Nat → St := fun i =>
    { env := [("sum", .int (totalSpec (items.take i))), (selfKey, shelfVal a)], out := st.out, heap := st.heap, frames := st.frames }
  have hcur : ∀ i, curFields (S i).env = some [("@items", .ref "Array" a)] := fun i => by
    simp [S, curFields, List.lookup, ctorKey, selfKey, shelfVal]
  let body : RubyM Value := do
    assign "sum" (← binop .add (← var "sum") (← dispatch (table ms (k + 3)) (← var "item") "value" []))
  have hE : sendBlock (table ms (k + 3)) (.ref "Array" a) "each" [] (blockM ["item"] ["item"] body) c (S 0) =
      (.ok (.ref "Array" a), S items.length) := by
    let blk : List Value → St → Outcome Value := fun ws s => (blockM ["item"] ["item"] body).run ws c s
    have hstep : ∀ i (hi : i < (refs items).length) (s : St), s = S i → ∃ v s',
        blk [(refs items)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      simp only [refs, List.length_map] at hi
      have hx : items[i] ∈ items := List.getElem_mem hi
      have hmul : Fits c.mode (items[i].2.1 * items[i].2.2) := by
        rcases hs with h | ⟨-, -, hb⟩
        · exact .inl h
        · exact fits_natAbs (by have := natAbs_mul_le (hb _ hx).1 (hb _ hx).2; omega)
      have hadd := totalSpec_take_succ items hi
      have hfit := fits_total (small_take hs (i + 1))
      rw [hadd] at hfit
      have hval : ∀ s : St, s.heap = st.heap → table ms (k + 3) (methodKey "Product" "value") [.ref "Product" items[i].1] c s =
          (.ok (.int (items[i].2.1 * items[i].2.2)), s) :=
        fun s hh => value_call (k + 1) items[i] c s (hh ▸ hp _ hx) hmul
      have hdv : ∀ s : St, s.heap = st.heap → dispatch (table ms (k + 3)) (.ref "Product" items[i].1) "value" [] c s =
          (.ok (.int (items[i].2.1 * items[i].2.2)), s) :=
        fun s hh => (dispatch_ref (cls := "Product") (f := "value") _ _ (by simp) (by simp) (by simp) _).trans (hval s hh)
      refine ⟨.int (totalSpec (items.take (i + 1))), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, body, S, refs, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym,
        Env.lookup_cons, hdv, evalBinOp_add hfit, hadd, selfKey]
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := refs items) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; exact ha) hstep (by simpa [refs] using hfuel) rfl
    simp only [refs, List.length_map] at hs'
    rw [sendBlock_array, ← hs']; exact h
  refine table_call_pure (m := ClassMember.toMethod "Shelf" (.defn Stock.Shelf.«total»)) (S items.length) (by with_unfolding_all rfl) rfl ?_ rfl rfl
    (by with_unfolding_all rfl)
  show denote (table ms (k + 3)) Stock.Shelf.«total».body c _ = _
  rw [Stock.Code.Shelf.«total_eq»]
  have hs0 : St.mk (Env.set ((ClassMember.toMethod "Shelf" (.defn Stock.Shelf.«total»)).params.zip [shelfVal a]) "sum" (.int 0))
      st.out st.heap st.frames = S 0 := by
    simp [S, Env.set, totalSpec, selfKey, ClassMember.toMethod, Stock.Shelf.«total»]
  simp only [Stock.Code.Shelf.«total», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  rw [hs0, ivar_run_of _ (hcur 0), bindO_ok, show Env.lookup [("@items", Value.ref "Array" a)] "@items" = .ref "Array" a from rfl]
  erw [hE]
  simp [var_run, S, List.take_length]
  rfl

/-- 品物の番地のリスト。 -/
def addrs (items : List Item) : List Nat := items.map (·.1)

theorem nodup_ne {l : List Nat} (h : l.Nodup) {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hne : i ≠ j) :
    l[i] ≠ l[j] := by
  rw [List.Nodup, List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne hne with h' | h'
  · exact h i j hi hj h'
  · exact fun e => h j i hj hi h' e.symm

/-- `restock` の繰り返しで、`i` 個目まで在庫を足したときの状態。 -/
def RestockInv (st : St) (E : Env) (a : Nat) (items : List Item) (n : Int) (i : Nat) (s : St) : Prop :=
  s.env = E ∧ s.out = st.out ∧ s.frames = st.frames ∧ s.heap.length = st.heap.length ∧
    arrGet s.heap a = some (refs items) ∧
    (∀ j (hj : j < items.length), ProdAt s.heap (if j < i then bump n items[j] else items[j])) ∧
    ∀ q, q ∉ addrs items → s.heap[q]? = st.heap[q]?

/-- **`Shelf#restock(n)`**: 棚のどの品物も、在庫の数を `n` 増やす。品物は配列の要素が指すヒープのオブジェクトなので、
書き換わるのは品物の番地だけで、配列（番地 `a`）・ほかの番地・出力・ローカル変数は変わらない。返り値は nil。 -/
theorem restock_call (k a : Nat) (items : List Item) (n : Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (refs items)) (hp : ∀ x ∈ items, ProdAt st.heap x) (hnd : (addrs items).Nodup)
    (hs : Small c.mode items n) (hfuel : items.length < c.fuel) :
    ∃ st', table ms (k + 3) (methodKey "Shelf" "restock") [shelfVal a, .int n] c st = (.ok .nil, st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.heap.length = st.heap.length ∧ arrGet st'.heap a = some (refs items) ∧
      (∀ x ∈ items, ProdAt st'.heap (bump n x)) ∧ ∀ q, q ∉ addrs items → st'.heap[q]? = st.heap[q]? := by
  let E : Env := [(selfKey, shelfVal a), ("n", .int n)]
  let body : RubyM Value := do
    dispatch (table ms (k + 2)) (← var "item") "qty=" [← binop .add (← dispatch (table ms (k + 2)) (← var "item") "qty" []) (← var "n")]
  let blk : List Value → St → Outcome Value := fun ws s => (blockM ["item"] ["item"] body).run ws c s
  let I := RestockInv st E a items n
  have hstep : ∀ i (hi : i < (refs items).length) (s : St), I i s → ∃ v s',
      blk [(refs items)[i]] s = (.ok v, s') ∧ I (i + 1) s' := by
    intro i hi s hI
    obtain ⟨he, ho, hfr, hl, hA, hP, hQ⟩ := hI
    simp only [refs, List.length_map] at hi
    have hx : items[i] ∈ items := List.getElem_mem hi
    obtain ⟨fs, hf, hpr, hq⟩ := hP i hi
    simp only [Nat.lt_irrefl, ite_false] at hf hpr hq
    have hfit : Fits c.mode (items[i].2.2 + n) := by
      rcases hs with h | ⟨-, hn, hb⟩
      · exact .inl h
      · exact fits_natAbs (by have := (hb _ hx).2; have := Int.natAbs_add_le items[i].2.2 n; omega)
    let r := items[i].1
    let H := s.heap.set r (.fields (Env.set fs "@qty" (.int (items[i].2.2 + n))))
    have hrd : ∀ s0 : St, s0.heap = s.heap → dispatch (table ms (k + 2)) (.ref "Product" r) "qty" [] c s0 = (.ok (.int items[i].2.2), s0) :=
      fun s0 hh => (dispatch_ref (cls := "Product") (f := "qty") _ _ (by simp) (by simp) (by simp) _).trans
        ((qty_read (hh ▸ hf)).trans (by rw [hq]))
    have hwr : ∀ s0 : St, s0.heap = s.heap → dispatch (table ms (k + 2)) (.ref "Product" r) "qty=" [.int (items[i].2.2 + n)] c s0 =
        (.ok (.int (items[i].2.2 + n)), { s0 with heap := H }) :=
      fun s0 hh => (dispatch_ref (cls := "Product") (f := "qty=") _ _ (by simp) (by simp) (by simp) _).trans
        ((qty_write (hh ▸ hf)).trans (by simp [St.setHeap, H, hh]))
    obtain ⟨env, out, heap, frames⟩ := s
    simp only at he ho hfr hl hA hf hQ hrd hwr H
    subst he
    refine ⟨.int (items[i].2.2 + n), { env := E, out := out, heap := H, frames := frames }, ?_, ?_⟩
    · simp [blk, body, refs, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, List.lookup,
        hrd, hwr, evalBinOp_add hfit, E, selfKey, r]
    · have hrl : r < heap.length := fieldsGet_lt hf
      have har : a ≠ r := fieldsGet_arrGet_ne hf hA
      refine ⟨rfl, ho, hfr, by simp [H, hl], by simp only [H]; rw [arrGet_set_ne (Ne.symm har)]; exact hA, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji
          simp only [Nat.lt_succ_self, ite_true, bump]
          refine ⟨_, fieldsGet_set_self hrl _, ?_, Env.lookup_set_self _ _ _⟩
          rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hpr
        · have hne : items[j].1 ≠ r := by
            have := nodup_ne hnd (i := j) (j := i) (by simp [addrs]; omega) (by simp [addrs]; omega) hji
            simpa [addrs] using this
          have hite : (if j < i + 1 then bump n items[j] else items[j]) = (if j < i then bump n items[j] else items[j]) := by
            have hc : (j < i + 1) ↔ (j < i) := by omega
            simp only [hc]
          rw [hite]
          obtain ⟨gs, hg, h1, h2⟩ := hP j hj
          have h1st : (if j < i then bump n items[j] else items[j]).1 = items[j].1 := by split <;> rfl
          refine ⟨gs, ?_, h1, h2⟩
          simp only [H]; rw [fieldsGet_set_ne (by rw [h1st]; exact Ne.symm hne)]; exact hg
      · intro q hq
        have hqr : q ≠ r := fun e => hq (e ▸ List.mem_map_of_mem hx)
        simp only [H]; rw [List.getElem?_set_ne (Ne.symm hqr)]; exact hQ q hq
  have h0 : I 0 { st with env := E } := by
    refine ⟨rfl, rfl, rfl, rfl, ha, fun j hj => by simpa using hp _ (List.getElem_mem hj), fun _ _ => rfl⟩
  obtain ⟨s', hE, hI⟩ := each_arr_inv (mode := c.mode) (blk := blk) (ys := refs items) (bound := c.fuel) I
    (fun i s h => h.2.2.2.2.1) hstep (by simpa [refs] using hfuel) h0
  obtain ⟨he, ho, hfr, hl, hA, hP, hQ⟩ := hI
  have hcur : curFields E = some [("@items", .ref "Array" a)] := by simp [E, curFields, List.lookup, ctorKey, selfKey, shelfVal]
  refine ⟨{ s' with env := st.env, frames := st.frames },
    table_call (m := ClassMember.toMethod "Shelf" (.defn Stock.Shelf.«restock»)) (st2 := s') (by with_unfolding_all rfl) rfl ?_
      (by with_unfolding_all rfl), rfl, ho, hl, hA, ?_, hQ⟩
  · have hS0 : ({ st with env := List.zip (ClassMember.toMethod "Shelf" (.defn Stock.Shelf.«restock»)).params [shelfVal a, .int n] } : St) =
        { st with env := E } := rfl
    rw [hS0]
    show denote (table ms (k + 2)) Stock.Shelf.«restock».body c _ = _
    rw [Stock.Code.Shelf.«restock_eq»]
    simp only [Stock.Code.Shelf.«restock», RubyM.bind_run, ivar_run_of (st := { st with env := E }) _ hcur, bindO_ok,
      show Env.lookup [("@items", Value.ref "Array" a)] "@items" = .ref "Array" a from rfl]
    rw [sendBlock_array]
    erw [hE]
    rfl
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := hP j hj
    simp only [refs, List.length_map, hj, ite_true] at this
    exact this

/-- `restock(n)` のあとの在庫の金額の合計は、単価の合計 × `n` だけ増える。 -/
theorem totalSpec_bump (items : List Item) (n : Int) :
    totalSpec (items.map (bump n)) = totalSpec items + n * (items.map fun x => x.2.1).sum := by
  induction items with
  | nil => simp [totalSpec]
  | cons x xs ih =>
    simp only [totalSpec, List.map_cons, List.sum_cons, bump] at ih ⊢
    rw [ih]; grind

end SpinelSem.Specs.Stock
