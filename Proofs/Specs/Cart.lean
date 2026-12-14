import SpinelSem.SpecSupport
import Proofs.Gen.Cart
import SpinelSem.ObjectLemmas
import SpinelSem.HeapLemmas

/-!
# lib/cart.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Cart.Code.<メソッド名>`）と、
それが評価器と一致すること（`Cart.Code.<メソッド名>_eq`）は `Proofs/Gen/Cart.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Cart

open SpinelSem SpinelSem.FromRuby

/-- **lib/cart.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Cart.program =
      { stdout := "1\n2\n3\n1440\n6\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### オブジェクトを配列に入れて持つ

`Item` は値のオブジェクト（initialize の外でインスタンス変数を書き換えない）で、`.obj "Item" [("@qty", q), ("@price", p)]` になる。
`Cart` も `@items` を initialize でしか代入しないので値のオブジェクトで、`@items` はヒープの番地 `a` の配列を指す。
`add` はその配列に `push` するので、書き換わるのはヒープの番地 `a` の配列だけ。

かごの中身は、単価と個数の組のリスト `items` で表す（番地 `a` の配列が `itemVals items`）。
`total` と `count` は配列の each の不変条件（`each_arr_inv`）で、「`i` 個目まで足したときの状態」を決めて示す。

前提: Spinel モードでは、商品の数・単価・個数の絶対値が 2^20 以下（`Small`。小計と合計が int64 に収まる）。
-/

/-- 2つのクラスを定義した後のメソッド表。 -/
abbrev ms : Methods := Cart.«Cart».methodsIn (Cart.«Item».methodsIn []) ++ Cart.«Item».methodsIn []

/-- 単価 `p`・個数 `q` の商品。 -/
def itemVal (x : Int × Int) : Value := .obj "Item" [("@qty", .int x.2), ("@price", .int x.1)]

/-- 番地 `a` の配列を `@items` に持つかご。 -/
def cartVal (a : Nat) : Value := .obj "Cart" [("@items", .ref "Array" a)]

/-- 商品の配列の要素。 -/
def itemVals (items : List (Int × Int)) : List Value := items.map itemVal

/-- 小計の合計の仕様。 -/
def totalSpec (items : List (Int × Int)) : Int := (items.map fun x => x.1 * x.2).sum

/-- 個数の合計の仕様。 -/
def countSpec (items : List (Int × Int)) : Int := (items.map fun x => x.2).sum

/-- Spinel モードでは、商品の数・単価・個数の絶対値が 2^20 以下。 -/
def Small (m : IntMode) (items : List (Int × Int)) : Prop :=
  m = .cruby ∨ (items.length ≤ 2 ^ 20 ∧ ∀ x ∈ items, x.1.natAbs ≤ 2 ^ 20 ∧ x.2.natAbs ≤ 2 ^ 20)

theorem fits_natAbs {m : IntMode} {n : Int} (h : n.natAbs ≤ 2 ^ 63 - 1) : Fits m n :=
  fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)

theorem natAbs_mul_le {a b : Int} {A B : Nat} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) : (a * b).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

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

theorem small_take {m : IntMode} {items : List (Int × Int)} (hs : Small m items) (i : Nat) : Small m (items.take i) := by
  rcases hs with h | ⟨hl, hx⟩
  · exact .inl h
  · exact .inr ⟨by simp; omega, fun x hx' => hx x (List.mem_of_mem_take hx')⟩

/-- 小計の合計は int64 に収まる。 -/
theorem fits_total {m : IntMode} {items : List (Int × Int)} (hs : Small m items) : Fits m (totalSpec items) := by
  rcases hs with h | ⟨hl, hx⟩
  · exact .inl h
  · refine fits_natAbs ?_
    have := natAbs_sum_le (items.map fun x => x.1 * x.2) (2 ^ 20 * 2 ^ 20) (by
      simp only [List.mem_map]
      rintro _ ⟨x, hx', rfl⟩
      exact natAbs_mul_le (hx x hx').1 (hx x hx').2)
    simp only [List.length_map] at this
    have := Nat.mul_le_mul_right (2 ^ 20 * 2 ^ 20) hl
    unfold totalSpec; omega

/-- 個数の合計は int64 に収まる。 -/
theorem fits_count {m : IntMode} {items : List (Int × Int)} (hs : Small m items) : Fits m (countSpec items) := by
  rcases hs with h | ⟨hl, hx⟩
  · exact .inl h
  · refine fits_natAbs ?_
    have := natAbs_sum_le (items.map fun x => x.2) (2 ^ 20) (by
      simp only [List.mem_map]
      rintro _ ⟨x, hx', rfl⟩
      exact (hx x hx').2)
    simp only [List.length_map] at this
    have := Nat.mul_le_mul_right (2 ^ 20) hl
    unfold countSpec; omega

theorem totalSpec_take_succ (items : List (Int × Int)) {i : Nat} (hi : i < items.length) :
    totalSpec (items.take (i + 1)) = totalSpec (items.take i) + items[i].1 * items[i].2 := by
  rw [totalSpec, totalSpec, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append]
  simp

theorem countSpec_take_succ (items : List (Int × Int)) {i : Nat} (hi : i < items.length) :
    countSpec (items.take (i + 1)) = countSpec (items.take i) + items[i].2 := by
  rw [countSpec, countSpec, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.sum_append]
  simp

/-- **`Item#subtotal`**: 単価 × 個数。 -/
theorem subtotal_call (k : Nat) (x : Int × Int) (c : Ctx) (st : St) (hfit : Fits c.mode (x.1 * x.2)) :
    table ms (k + 2) (methodKey "Item" "subtotal") [itemVal x] c st = (.ok (.int (x.1 * x.2)), st) := by
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, itemVal x)] } := ⟨_, rfl⟩
  have hself : selfVal c S = (.ok (itemVal x), S) := by simp [hS, selfVal, evalSelf, liftE, selfKey]
  refine table_call_pure S (m := ClassMember.toMethod "Item" (.defn Cart.Item.«subtotal»)) (by with_unfolding_all rfl) rfl ?_
    (by rw [hS]) (by rw [hS]) (by with_unfolding_all rfl)
  have hS0 : ({ st with env := List.zip (ClassMember.toMethod "Item" (.defn Cart.Item.«subtotal»)).params [itemVal x] } : St) = S := by
    rw [hS]; rfl
  rw [hS0]
  show denote (table ms (k + 1)) Cart.Item.«subtotal».body c S = _
  rw [Cart.Code.Item.«subtotal_eq»]
  simp only [Cart.Code.Item.«subtotal», RubyM.bind_run, hself, bindO_ok, itemVal,
    dispatch_reader (by simp) (show ms.find? (methodKey "Item" "price") = some (ClassMember.toMethod "Item" (.reader "price")) by with_unfolding_all rfl),
    dispatch_reader (by simp) (show ms.find? (methodKey "Item" "qty") = some (ClassMember.toMethod "Item" (.reader "qty")) by with_unfolding_all rfl),
    show Env.lookup [("@qty", .int x.2), ("@price", .int x.1)] ("@" ++ "price") = .int x.1 from rfl,
    show Env.lookup [("@qty", .int x.2), ("@price", .int x.1)] ("@" ++ "qty") = .int x.2 from rfl,
    binop_int, evalBinOp_mul hfit, liftE_ok]

/-- **`Cart.new`**: ヒープの末尾に空の配列を置き、それを `@items` に持つかごを返す。 -/
theorem cart_new (k : Nat) (c : Ctx) (st : St) :
    newObj (table ms (k + 1)) "Cart" [] c st = (.ok (cartVal st.heap.length), { st with heap := st.heap ++ [.arr []] }) := by
  rw [newObj, show ctorName "Cart" = "Cart#initialize" from rfl]
  refine (table_call (m := ClassMember.toMethod "Cart" (.defn Cart.Cart.«initialize»)) (v := cartVal st.heap.length)
    (st2 := { st with env := [(ctorKey, cartVal st.heap.length)], heap := st.heap ++ [.arr []] })
    (by with_unfolding_all rfl) rfl ?_ (by with_unfolding_all rfl)).trans ?_
  · have hinit : Cart.Cart.«initialize».name = "initialize" := rfl
    have hp : Cart.Cart.«initialize».params = [] := rfl
    simp only [ClassMember.toMethod, hinit, hp, ite_true, List.zip_cons_cons, List.zip_nil_right, denote_seq]
    rw [Cart.Code.Cart.«initialize_eq»]
    simp only [Cart.Code.Cart.«initialize», RubyM.bind_run, arrLit, allocO, bindO_ok]
    rw [ivarSet_run_of _ _ (cls := "Cart") (fs := []) rfl]
    simp [bindO_ok, denote, var, Env.set, Env.lookup, ctorKey, cartVal]
  · rfl

/-- **`Cart#add(item)`**: 番地 `a` の配列の末尾に商品を足し、足したあとの商品の数を返す。ほかの番地・出力・ローカル変数は変えない。 -/
theorem add_call (k : Nat) (a : Nat) (items : List (Int × Int)) (x : Int × Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (itemVals items)) :
    table ms (k + 1) (methodKey "Cart" "add") [cartVal a, itemVal x] c st =
      (.ok (.int (items.length + 1)), st.setHeap a (.arr (itemVals (items ++ [x])))) := by
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, cartVal a), ("item", itemVal x)] } := ⟨_, rfl⟩
  have hSh : S.heap = st.heap := by rw [hS]
  have hcur : curFields S.env = some [("@items", .ref "Array" a)] := by
    rw [hS]; exact curFields_self _ _ (by simp [ctorKey, List.lookup])
  have hal := arrGet_lt ha
  have hpush := arr_push_run (mode := c.mode) (hSh.trans rfl) ha (itemVal x)
  have hlen : arraySendO c.mode a "length" [] (S.setHeap a (.arr (itemVals items ++ [itemVal x]))) =
      (.ok (.int (items.length + 1)), S.setHeap a (.arr (itemVals items ++ [itemVal x]))) := by
    simp [arraySendO, St.setHeap, hSh, arrGet_set_self hal, itemVals]
  have hcur' : curFields (S.setHeap a (.arr (itemVals items ++ [itemVal x]))).env = some [("@items", .ref "Array" a)] := hcur
  refine (table_call (m := ClassMember.toMethod "Cart" (.defn Cart.Cart.«add»)) (v := .int (items.length + 1))
    (st2 := S.setHeap a (.arr (itemVals items ++ [itemVal x]))) (by with_unfolding_all rfl) rfl ?_ (by with_unfolding_all rfl)).trans ?_
  · have hS0 : ({ st with env := List.zip (ClassMember.toMethod "Cart" (.defn Cart.Cart.«add»)).params [cartVal a, itemVal x] } : St) = S := by
      rw [hS]; rfl
    rw [hS0]
    show denote (table ms k) Cart.Cart.«add».body c S = _
    rw [Cart.Code.Cart.«add_eq»]
    have hv : var "item" c S = (.ok (itemVal x), S) := by rw [var_run, hS]; rfl
    simp only [Cart.Code.Cart.«add», RubyM.bind_run, ivar_run_of _ hcur, ivar_run_of _ hcur', hv, bindO_ok,
      show Env.lookup [("@items", Value.ref "Array" a)] "@items" = .ref "Array" a from rfl, dispatch_array, hpush, hlen]
  · simp [St.setHeap, hS, itemVals]

/-- **`Cart#total`**: かごの商品の小計の合計。状態は変えない。 -/
theorem total_call (k : Nat) (a : Nat) (items : List (Int × Int)) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (itemVals items)) (hs : Small c.mode items) (hfuel : items.length < c.fuel) :
    table ms (k + 3) (methodKey "Cart" "total") [cartVal a] c st = (.ok (.int (totalSpec items)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let S : Nat → St := fun i =>
    { env := [("sum", .int (totalSpec (items.take i))), (selfKey, cartVal a)], out := st.out, heap := st.heap, frames := st.frames }
  have hcur : ∀ i, curFields (S i).env = some [("@items", .ref "Array" a)] := fun i => by
    simp [S, curFields, List.lookup, ctorKey, selfKey, cartVal]
  let body : RubyM Value := do
    assign "sum" (← binop .add (← var "sum") (← dispatch (table ms (k + 2)) (← var "item") "subtotal" []))
  have hE : sendBlock (table ms (k + 2)) (.ref "Array" a) "each" [] (blockM ["item"] ["item"] body) c (S 0) =
      (.ok (.ref "Array" a), S items.length) := by
    let blk : List Value → St → Outcome Value := fun ws s => (blockM ["item"] ["item"] body).run ws c s
    have hstep : ∀ i (hi : i < (itemVals items).length) (s : St), s = S i → ∃ v s',
        blk [(itemVals items)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      simp only [itemVals, List.length_map] at hi
      have hx : items[i] ∈ items := List.getElem_mem hi
      have hmul : Fits c.mode (items[i].1 * items[i].2) := by
        rcases hs with h | ⟨-, hb⟩
        · exact .inl h
        · exact fits_natAbs (by have := natAbs_mul_le (hb _ hx).1 (hb _ hx).2; omega)
      have hadd := totalSpec_take_succ items hi
      have hfit := fits_total (small_take hs (i + 1))
      rw [hadd] at hfit
      have hsub : ∀ s : St, table ms (k + 2) (methodKey "Item" "subtotal")
          [.obj "Item" [("@qty", .int items[i].2), ("@price", .int items[i].1)]] c s = (.ok (.int (items[i].1 * items[i].2)), s) :=
        fun s => subtotal_call k items[i] c s hmul
      refine ⟨.int (totalSpec (items.take (i + 1))), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, body, S, itemVals, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym,
        Env.lookup_cons, hsub, evalBinOp_add hfit, hadd, itemVal, selfKey]
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := itemVals items) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; exact ha) hstep (by simpa [itemVals] using hfuel) rfl
    simp only [itemVals, List.length_map] at hs'
    rw [sendBlock_array, ← hs']; exact h
  refine table_call_pure (m := ClassMember.toMethod "Cart" (.defn Cart.Cart.«total»)) (S items.length) (by with_unfolding_all rfl) rfl ?_ rfl rfl
    (by with_unfolding_all rfl)
  show denote (table ms (k + 2)) Cart.Cart.«total».body c _ = _
  rw [Cart.Code.Cart.«total_eq»]
  have hs0 : St.mk (Env.set ((ClassMember.toMethod "Cart" (.defn Cart.Cart.«total»)).params.zip [cartVal a]) "sum" (.int 0))
      st.out st.heap st.frames = S 0 := by
    simp [S, Env.set, totalSpec, selfKey, ClassMember.toMethod, Cart.Cart.«total»]
  simp only [Cart.Code.Cart.«total», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  rw [hs0, ivar_run_of _ (hcur 0), bindO_ok, show Env.lookup [("@items", Value.ref "Array" a)] "@items" = .ref "Array" a from rfl]
  erw [hE]
  simp [var_run, S, List.take_length]
  rfl

/-- **`Cart#count`**: かごの商品の個数の合計。状態は変えない。 -/
theorem count_call (k : Nat) (a : Nat) (items : List (Int × Int)) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (itemVals items)) (hs : Small c.mode items) (hfuel : items.length < c.fuel) :
    table ms (k + 2) (methodKey "Cart" "count") [cartVal a] c st = (.ok (.int (countSpec items)), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let S : Nat → St := fun i =>
    { env := [("n", .int (countSpec (items.take i))), (selfKey, cartVal a)], out := st.out, heap := st.heap, frames := st.frames }
  have hcur : ∀ i, curFields (S i).env = some [("@items", .ref "Array" a)] := fun i => by
    simp [S, curFields, List.lookup, ctorKey, selfKey, cartVal]
  let body : RubyM Value := do
    assign "n" (← binop .add (← var "n") (← dispatch (table ms (k + 1)) (← var "item") "qty" []))
  have hE : sendBlock (table ms (k + 1)) (.ref "Array" a) "each" [] (blockM ["item"] ["item"] body) c (S 0) =
      (.ok (.ref "Array" a), S items.length) := by
    let blk : List Value → St → Outcome Value := fun ws s => (blockM ["item"] ["item"] body).run ws c s
    have hstep : ∀ i (hi : i < (itemVals items).length) (s : St), s = S i → ∃ v s',
        blk [(itemVals items)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      simp only [itemVals, List.length_map] at hi
      have hadd := countSpec_take_succ items hi
      have hfit := fits_count (small_take hs (i + 1))
      rw [hadd] at hfit
      have hq : ∀ s : St, table ms (k + 1) (methodKey "Item" "qty")
          [.obj "Item" [("@qty", .int items[i].2), ("@price", .int items[i].1)]] c s = (.ok (.int items[i].2), s) := fun s => by
        rw [table_reader (by with_unfolding_all rfl)]; rfl
      refine ⟨.int (countSpec (items.take (i + 1))), S (i + 1), ?_, rfl⟩
      simp [List.lookup, blk, body, S, itemVals, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym,
        Env.lookup_cons, hq, evalBinOp_add hfit, hadd, itemVal, selfKey]
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := itemVals items) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; exact ha) hstep (by simpa [itemVals] using hfuel) rfl
    simp only [itemVals, List.length_map] at hs'
    rw [sendBlock_array, ← hs']; exact h
  refine table_call_pure (m := ClassMember.toMethod "Cart" (.defn Cart.Cart.«count»)) (S items.length) (by with_unfolding_all rfl) rfl ?_ rfl rfl
    (by with_unfolding_all rfl)
  show denote (table ms (k + 1)) Cart.Cart.«count».body c _ = _
  rw [Cart.Code.Cart.«count_eq»]
  have hs0 : St.mk (Env.set ((ClassMember.toMethod "Cart" (.defn Cart.Cart.«count»)).params.zip [cartVal a]) "n" (.int 0))
      st.out st.heap st.frames = S 0 := by
    simp [S, Env.set, countSpec, selfKey, ClassMember.toMethod, Cart.Cart.«count»]
  simp only [Cart.Code.Cart.«count», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  rw [hs0, ivar_run_of _ (hcur 0), bindO_ok, show Env.lookup [("@items", Value.ref "Array" a)] "@items" = .ref "Array" a from rfl]
  erw [hE]
  simp [var_run, S, List.take_length]
  rfl

/-- かごに商品を足すと、小計の合計はその商品の小計だけ増える。 -/
theorem totalSpec_add (items : List (Int × Int)) (x : Int × Int) : totalSpec (items ++ [x]) = totalSpec items + x.1 * x.2 := by
  simp [totalSpec]

/-- 個数の合計も、足した商品の個数だけ増える。 -/
theorem countSpec_add (items : List (Int × Int)) (x : Int × Int) : countSpec (items ++ [x]) = countSpec items + x.2 := by
  simp [countSpec]

end SpinelSem.Specs.Cart
