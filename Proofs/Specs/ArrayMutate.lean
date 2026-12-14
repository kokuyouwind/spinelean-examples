import SpinelSem.SpecSupport
import Proofs.Gen.ArrayMutate
import SpinelSem.HeapLemmas
import SpinelSem.LogicLemmas
import SpinelSem.Specs.InsertionSort

/-!
# lib/array_mutate.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayMutate.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayMutate.Code.<メソッド名>_eq`）は `Proofs/Gen/ArrayMutate.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayMutate

open SpinelSem SpinelSem.FromRuby

/-- **lib/array_mutate.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayMutate.program =
      { stdout := "[6, 2, 8, 2, 10]\n[10, 2, 8, 2, 6]\n[1, 2, 2, 5, 5, 6, 9]\n[]\n[8]\n[]\n[1, 2, 3]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.Specs.InsertionSort (heap_set_same ins isort SortedL isort_sorted isort_perm isort_snoc isort_length getD_mid)

/-!
### 配列をその場で書き換える

挿入ソートの仕様の関数 `isort`・`ins` と、その性質（整列済み・並べ替え）は spinelean のテストプログラム集の
`SpinelSem.Specs.InsertionSort` にあるものを使う（Ruby の書き方は違うが、仕様は同じ）。

メソッドが配列を書き換えると、結果はヒープの変化として仕様に書く。配列はヒープの番地 `a` に整数の列 `xs` があるもの
（`arrGet st.heap a = some (ints xs)`）として渡し、仕様は「呼んだあとのヒープは、番地 `a` だけを `ys` にしたもの」
（`st'.heap = st.heap.set a (.arr (ints ys))`）と書く。ほかの番地は変わらない。
while の不変条件も同じ形で、「`i` 回まわったあとのヒープ」を書く。
-/

/-- 前から `i` 個を2倍にした列。 -/
def doubledUpTo (xs : List Int) (i : Nat) : List Int := (xs.take i).map (· * 2) ++ xs.drop i

theorem doubledUpTo_length (xs : List Int) (i : Nat) (hi : i ≤ xs.length) : (doubledUpTo xs i).length = xs.length := by
  simp [doubledUpTo]; omega

/-- `double_all(a)` の本体: 番地 `a` の整数の配列 `xs` をその場で `xs.map (· * 2)` にし、同じ配列を返す。 -/
theorem double_all_body (xs : List Int) (a : Nat) (c : Ctx) (call : Callee) (st : St)
    (ha : arrGet st.heap a = some (ints xs))
    (hdbl : ∀ x ∈ xs, Fits c.mode (x * 2)) (hlen : Fits c.mode xs.length) (hfuel : xs.length < c.fuel) :
    ∃ st', ArrayMutate.Code.«double_all» call c { st with env := [("a", .ref "Array" a)] } =
      (.ok (.ref "Array" a), st') ∧ st'.out = st.out ∧ st'.heap = st.heap.set a (.arr (ints (xs.map (· * 2)))) := by
  have hf : ∀ z : Int, 0 ≤ z → z ≤ xs.length → Fits c.mode z := by
    intro z h0 h1
    rcases hlen with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr ⟨by unfold int64Min; omega, by omega⟩
  have hal := arrGet_lt ha
  simp only [ArrayMutate.Code.«double_all», RubyM.bind_run, bindO_ok, lit_run (hf 0 (by omega) (by omega)), assign_run]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "a" = .ref "Array" a ∧
    ∃ i : Nat, i ≤ xs.length ∧ s.env.lookup "i" = .int i ∧ s.heap = st.heap.set a (.arr (ints (doubledUpTo xs i)))
  let Q : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "a" = .ref "Array" a ∧
    s.heap = st.heap.set a (.arr (ints (xs.map (· * 2))))
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int i => (xs.length - i).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨rfl, by simp [Env.lookup_set_of_ne, Env.lookup_cons], 0, by omega, by simp [Env.lookup_set_self], ?_⟩
    simp [doubledUpTo, heap_set_same ha]
  case μ0 =>
    simp only [μ, Env.lookup_set_self]
    omega
  case step =>
    clear hW
    rintro s ⟨hout, hsa, i, hil, hsi, hheap⟩
    have hga : arrGet s.heap a = some (ints (doubledUpTo xs i)) := by rw [hheap]; exact arrGet_set_self hal _
    have hLl := doubledUpTo_length xs i hil
    refine ⟨.bool (decide ((i : Int) < xs.length)), s, ?_, ?_, ?_⟩
    · simp only [rubym, hsi, hsa, dispatch_array, arr_size_run (h := hga) rfl, ints_length, hLl]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hlt : i < xs.length := by exact_mod_cast hc
      have hget : (doubledUpTo xs i).getD i 0 = xs.getD i 0 := by
        simp [doubledUpTo, List.getD_eq_getElem?_getD, List.getElem?_append_right, Nat.le_of_lt hlt]
      have hix : arrIndex (ints (doubledUpTo xs i)) (i : Int) = .int (xs.getD i 0) := by
        rw [arrIndex_ints _ (by omega), hget]
      have hmul : Fits c.mode (xs.getD i 0 * 2) := hdbl _ (by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt])
      have hset : arrSet (ints (doubledUpTo xs i)) (i : Int) (.int (xs.getD i 0 * 2)) =
          .ok (ints (doubledUpTo xs (i + 1))) := by
        rw [arrSet_ints _ (by omega)]
        congr 2
        have hdrop : xs.drop i = xs.getD i 0 :: xs.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons hlt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        have htake : xs.take (i + 1) = xs.take i ++ [xs.getD i 0] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        have hl : ((xs.take i).map (· * 2)).length = i := by simp; omega
        simp only [doubledUpTo, hdrop, htake, List.map_append]
        rw [List.set_append_right _ _ (by omega), hl]
        simp
      have hadd1 : Fits c.mode ((i : Int) + 1) := hf _ (by omega) (by omega)
      refine ⟨.int ((i : Int) + 1),
        { s with env := s.env.set "i" (.int ((i : Int) + 1)), heap := s.heap.set a (.arr (ints (doubledUpTo xs (i + 1)))) },
        ?_, ?_, ?_⟩
      · simp only [rubym, hsi, hsa, dispatch_array, arr_index_run (h := hga) rfl, hix, evalBinOp_mul hmul,
          lit_run (fits_of_le (by decide) (by decide) : Fits c.mode 2), arr_set_run (h := hga) (hs := hset) rfl,
          lit_run (hf 1 (by omega) (by omega)), St.setHeap_env, strDeref_int, evalBinOp_add hadd1, bindO_ok, liftE]
        rfl
      · refine ⟨hout, by simp [Env.lookup_set_of_ne, hsa], i + 1, by omega, by simp [Env.lookup_set_self], ?_⟩
        simp [hheap, List.set_set]
      · simp only [μ, Env.lookup_set_self, hsi]
        omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
      have hi : i = xs.length := by omega
      refine ⟨hout, hsa, ?_⟩
      rw [hheap, hi]
      simp [doubledUpTo]
  obtain ⟨s', rfl, hout, hsa, hheap⟩ := hres
  exact ⟨s', by simp only [rubym, hsa], hout, hheap⟩

/-- lib/array_mutate.rb のメソッド表。 -/
def ms : Methods :=
  [ArrayMutate.«double_all», ArrayMutate.«swap», ArrayMutate.«reverse_in_place», ArrayMutate.«insertion_sort»]

/-- **`double_all(a)` の仕様**: `a` が整数の配列 `xs` なら、番地 `a` の配列をその場で `xs.map (· * 2)` にし、同じ配列を返す。
ローカル変数・出力・ほかの番地は変えない。Spinel モードでは2倍した値と長さが int64 に収まること。
while の上限（fuel）は長さより大きいこと。 -/
theorem double_all_call (xs : List Int) (a k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints xs))
    (hdbl : ∀ x ∈ xs, Fits c.mode (x * 2)) (hlen : Fits c.mode xs.length) (hfuel : xs.length < c.fuel) :
    ∃ st', table ms (k + 1) "double_all" [.ref "Array" a] c st = (.ok (.ref "Array" a), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.heap = st.heap.set a (.arr (ints (xs.map (· * 2)))) := by
  obtain ⟨st2, h, ho, hh⟩ := double_all_body xs a c (table ms k) st ha hdbl hlen hfuel
  refine ⟨{ st2 with env := st.env, frames := st.frames }, table_call (m := ArrayMutate.«double_all») rfl rfl ?_, rfl, ho, hh⟩
  rw [ArrayMutate.Code.«double_all_eq»]
  exact h

/-- CRuby モード（多倍長の整数）では、どんな整数の配列でも `double_all(a)` は配列を `xs.map (· * 2)` にする。 -/
theorem double_all_call_cruby (xs : List Int) (a k : Nat) (c : Ctx) (st : St) (hm : c.mode = .cruby)
    (ha : arrGet st.heap a = some (ints xs)) (hfuel : xs.length < c.fuel) :
    ∃ st', table ms (k + 1) "double_all" [.ref "Array" a] c st = (.ok (.ref "Array" a), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.heap = st.heap.set a (.arr (ints (xs.map (· * 2)))) :=
  double_all_call xs a k c st ha (fun _ _ => .inl hm) (.inl hm) hfuel

/-! ### 入れ替えと反転 -/

/-- `i` 番目と `j` 番目を入れ替えた列。 -/
def swapL (zs : List Int) (i j : Nat) : List Int := (zs.set i (zs.getD j 0)).set j (zs.getD i 0)

theorem swapL_length (zs : List Int) (i j : Nat) : (swapL zs i j).length = zs.length := by simp [swapL]

/-- **`swap(a, i, j)` の仕様**: 番地 `a` の整数の配列 `zs` の `i` 番目と `j` 番目を入れ替え（`swapL zs i j`）、nil を返す。
ローカル変数・出力・ほかの番地は変えない。`i`・`j` は配列の中の添字であること。 -/
theorem swap_call (zs : List Int) (a i j k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints zs)) (hi : i < zs.length) (hj : j < zs.length) :
    ∃ st', table ms (k + 1) "swap" [.ref "Array" a, .int i, .int j] c st = (.ok .nil, st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.heap = st.heap.set a (.arr (ints (swapL zs i j))) := by
  have hal := arrGet_lt ha
  have hs1 : arrSet (ints zs) (i : Int) (.int (zs.getD j 0)) = .ok (ints (zs.set i (zs.getD j 0))) := arrSet_ints _ hi _
  have hs2 : arrSet (ints (zs.set i (zs.getD j 0))) (j : Int) (.int (zs.getD i 0)) = .ok (ints (swapL zs i j)) :=
    arrSet_ints _ (by simpa using hj) _
  have ha1 : arrGet (st.heap.set a (.arr (ints (zs.set i (zs.getD j 0))))) a = some (ints (zs.set i (zs.getD j 0))) :=
    arrGet_set_self hal _
  suffices hb : ∃ st2, ArrayMutate.Code.«swap» (table ms k) c
      { st with env := [("a", .ref "Array" a), ("i", .int i), ("j", .int j)] } = (.ok .nil, st2) ∧
      st2.out = st.out ∧ st2.heap = st.heap.set a (.arr (ints (swapL zs i j))) by
    obtain ⟨st2, h2, ho, hh⟩ := hb
    refine ⟨{ st2 with env := st.env, frames := st.frames }, table_call (m := ArrayMutate.«swap») rfl rfl ?_, rfl, ho, hh⟩
    rw [ArrayMutate.Code.«swap_eq»]
    exact h2
  have hx : arrIndex (ints zs) (i : Int) = .int (zs.getD i 0) := arrIndex_ints _ hi
  have hy : arrIndex (ints zs) (j : Int) = .int (zs.getD j 0) := arrIndex_ints _ hj
  have hja : ∀ v, (Env.set [("a", Value.ref "Array" a), ("i", Value.int i), ("j", Value.int j)] "t" v).lookup "j"
      = .int j := by intro v; simp [Env.lookup_set_of_ne, Env.lookup_cons]
  have hia : ∀ v, (Env.set [("a", Value.ref "Array" a), ("i", Value.int i), ("j", Value.int j)] "t" v).lookup "i"
      = .int i := by intro v; simp [Env.lookup_set_of_ne, Env.lookup_cons]
  have haa : ∀ v, (Env.set [("a", Value.ref "Array" a), ("i", Value.int i), ("j", Value.int j)] "t" v).lookup "a"
      = .ref "Array" a := by intro v; simp [Env.lookup_set_of_ne, Env.lookup_cons]
  simp only [List.getD_eq_getElem?_getD] at hs1 hs2 ha1
  simp [-bind_pure_comp, ArrayMutate.Code.«swap», RubyM.bind_run, bindO_ok, var_run, assign_run, Env.lookup_cons,
    dispatch_array, arr_index_run (h := ha), hx, hy, haa, hia, hja, Env.lookup_set_self,
    arr_set_run (h := ha) (hs := hs1), St.setHeap_env]
  rw [arr_set_run (h := ha1) (hs := hs2) (by simp)]
  simp [St.setHeap]

/-- 両端から `k` 組を入れ替えたあとの列 `zs`: 前の `k` 個と後ろの `k` 個は反転した位置の要素、真ん中はそのまま。 -/
def RevUpTo (xs : List Int) (k : Nat) (zs : List Int) : Prop :=
  zs.length = xs.length ∧ ∀ p, p < xs.length →
    zs.getD p 0 = xs.getD (if p < k ∨ xs.length - k ≤ p then xs.length - 1 - p else p) 0

theorem revUpTo_zero (xs : List Int) : RevUpTo xs 0 xs := by
  refine ⟨rfl, fun p hp => ?_⟩
  rw [ite_eq_right (by omega)]

theorem getD_set (l : List Int) (i p : Nat) (v : Int) :
    (l.set i v).getD p 0 = if i = p ∧ p < l.length then v else l.getD p 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : i = p <;> by_cases h2 : p < l.length <;> simp [h1, h2]

/-- 位置が等しければ要素も等しい（`xs.getD (if ...) 0` どうしを比べるときに使う）。 -/
theorem getD_congr (xs : List Int) {p q : Nat} (h : p = q) : xs.getD p 0 = xs.getD q 0 := by rw [h]

/-- 両端の `k` 番目と `n - 1 - k` 番目を入れ替えると、入れ替えた組が1つ増える。 -/
theorem revUpTo_succ {xs zs : List Int} {k : Nat} (h : RevUpTo xs k zs) (hk : k < xs.length - 1 - k) :
    RevUpTo xs (k + 1) (swapL zs k (xs.length - 1 - k)) := by
  obtain ⟨hl, hp⟩ := h
  refine ⟨by simp [swapL_length, hl], fun p hpn => ?_⟩
  have hk1 := hp k (by omega)
  have hk2 := hp (xs.length - 1 - k) (by omega)
  rw [swapL, getD_set, getD_set, List.length_set, hl]
  by_cases hpj : p = xs.length - 1 - k
  · rw [ite_eq_left ⟨hpj.symm, hpn⟩, hk1]
    apply getD_congr
    split <;> (try split) <;> omega
  · rw [ite_eq_right (fun h => hpj h.1.symm)]
    by_cases hpk : p = k
    · rw [ite_eq_left ⟨hpk.symm, hpn⟩, hk2]
      apply getD_congr
      split <;> (try split) <;> omega
    · rw [ite_eq_right (fun h => hpk h.1.symm), hp p hpn]
      apply getD_congr
      split <;> (try split) <;> omega

/-- 入れ替えが真ん中まで進めば、列は反転したもの。 -/
theorem revUpTo_done {xs zs : List Int} {k : Nat} (h : RevUpTo xs k zs) (hk : xs.length ≤ 2 * k + 1) : zs = xs.reverse := by
  obtain ⟨hl, hp⟩ := h
  apply List.ext_getElem (by simp [hl])
  intro p h1 h2
  have h3 := hp p (by omega)
  have hq : (if p < k ∨ xs.length - k ≤ p then xs.length - 1 - p else p) = xs.length - 1 - p := by
    split <;> (try split) <;> omega
  rw [hq] at h3
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (show xs.length - 1 - p < xs.length by omega),
    Option.getD_some] at h3
  rw [h3, List.getElem_reverse]

/-- **`reverse_in_place(a)` の仕様**: `a` が整数の配列 `xs` なら、番地 `a` の配列をその場で `xs.reverse` にし、同じ配列を返す。
ローカル変数・出力・ほかの番地は変えない。Spinel モードでは長さが int64 に収まること。while の上限（fuel）は長さより大きいこと。
不変条件は「`k` 回まわったあと、`i = k`・`j = n - 1 - k` で、配列は両端から `k` 組を入れ替えたもの（`RevUpTo xs k`）」。 -/
theorem reverse_in_place_call (xs : List Int) (a k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints xs)) (hlen : Fits c.mode xs.length) (hfuel : xs.length < c.fuel) :
    ∃ st', table ms (k + 2) "reverse_in_place" [.ref "Array" a] c st = (.ok (.ref "Array" a), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.heap = st.heap.set a (.arr (ints xs.reverse)) := by
  have hf : ∀ z : Int, -1 ≤ z → z ≤ xs.length → Fits c.mode z := by
    intro z h0 h1
    rcases hlen with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr ⟨by unfold int64Min; omega, by omega⟩
  have hal := arrGet_lt ha
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  suffices hb : ∃ st2, ArrayMutate.Code.«reverse_in_place» (table ms (k + 1)) c { st with env := [("a", .ref "Array" a)] } =
      (.ok (.ref "Array" a), st2) ∧ st2.out = st.out ∧ st2.heap = st.heap.set a (.arr (ints xs.reverse)) by
    obtain ⟨st2, h2, ho, hh⟩ := hb
    refine ⟨{ st2 with env := st.env, frames := st.frames }, table_call (m := ArrayMutate.«reverse_in_place») rfl rfl ?_,
      rfl, ho, hh⟩
    rw [ArrayMutate.Code.«reverse_in_place_eq»]
    exact h2
  simp only [ArrayMutate.Code.«reverse_in_place», RubyM.bind_run, bindO_ok, lit_run (hf 0 (by omega) (by omega)), assign_run,
    var_run, Env.lookup_set_of_ne _ _ (show "a" ≠ "i" by decide), Env.lookup_cons, ↓reduceIte, dispatch_array,
    arr_size_run (h := ha), ints_length, lit_run hc1, strDeref_int, rubym,
    evalBinOp_sub (hf ((xs.length : Int) - 1) (by omega) (by omega)), liftE]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "a" = .ref "Array" a ∧
    ∃ i : Nat, i ≤ xs.length ∧ s.env.lookup "i" = .int i ∧ s.env.lookup "j" = .int ((xs.length : Int) - 1 - i) ∧
      ∃ zs, RevUpTo xs i zs ∧ s.heap = st.heap.set a (.arr (ints zs))
  let Q : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "a" = .ref "Array" a ∧
    s.heap = st.heap.set a (.arr (ints xs.reverse))
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int i => (xs.length - i).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨rfl, by simp [Env.lookup_set_of_ne, Env.lookup_cons], 0, by omega, by simp [Env.lookup_set_of_ne, Env.lookup_set_self],
      by simp [Env.lookup_set_self], xs, revUpTo_zero xs, by simp [heap_set_same ha]⟩
  case μ0 =>
    simp only [μ, Env.lookup_set_of_ne _ _ (show "i" ≠ "j" by decide), Env.lookup_set_self]
    omega
  case step =>
    clear hW
    rintro s ⟨hout, hsa, i, hin, hsi, hsj, zs, hR, hheap⟩
    have hga : arrGet s.heap a = some (ints zs) := by rw [hheap]; exact arrGet_set_self hal _
    refine ⟨.bool (decide ((i : Int) < (xs.length : Int) - 1 - i)), s, ?_, ?_, ?_⟩
    · simp only [rubym, hsi, hsj]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hk : i < xs.length - 1 - i := by omega
      have hj : ((xs.length - 1 - i : Nat) : Int) = (xs.length : Int) - 1 - i := by omega
      obtain ⟨s3, h3, he3, ho3, hh3⟩ := swap_call zs a i (xs.length - 1 - i) k c s hga (by rw [hR.1]; omega) (by rw [hR.1]; omega)
      rw [hj] at h3
      have hadd : Fits c.mode ((i : Int) + 1) := hf _ (by omega) (by omega)
      have hsub : Fits c.mode ((xs.length : Int) - 1 - i - 1) := hf _ (by omega) (by omega)
      refine ⟨.int ((xs.length : Int) - 1 - i - 1),
        { s3 with env := (s3.env.set "i" (.int ((i : Int) + 1))).set "j" (.int ((xs.length : Int) - 1 - i - 1)) }, ?_, ?_, ?_⟩
      · simp only [rubym, hsa, hsi, hsj, h3, he3, evalBinOp_add hadd, lit_run hc1,
          Env.lookup_set_of_ne _ _ (show "j" ≠ "i" by decide), evalBinOp_sub hsub]
      · refine ⟨by rw [ho3, hout], by simp [Env.lookup_set_of_ne, he3, hsa], i + 1, by omega,
          by simp [Env.lookup_set_of_ne, Env.lookup_set_self], by simp [Env.lookup_set_self]; omega,
          swapL zs i (xs.length - 1 - i), revUpTo_succ hR hk, by simp [hh3, hheap, List.set_set]⟩
      · simp only [μ, Env.lookup_set_of_ne _ _ (show "i" ≠ "j" by decide), Env.lookup_set_self, hsi]
        omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
      refine ⟨hout, hsa, ?_⟩
      rw [hheap, revUpTo_done hR (by omega)]
  obtain ⟨s', rfl, hout, hsa, hheap⟩ := hres
  exact ⟨s', by simp only [rubym, hsa], hout, hheap⟩

/-! ### 挿入ソート（while の中に while） -/

/-- `v` 以下のものが前に `j` 個、`v` より大きいものが後ろに並んでいれば、`ins v ys` はその境目に `v` を入れたもの。 -/
theorem ins_split (v : Int) : ∀ (ys : List Int) (j : Nat), (∀ y ∈ ys.take j, y ≤ v) → (∀ y ∈ ys.drop j, v < y) →
    ins v ys = ys.take j ++ v :: ys.drop j
  | [], _, _, _ => by simp [ins]
  | y :: ys, 0, _, hgt => by
    have hy : v < y := hgt y (by simp)
    simp [ins, hy]
  | y :: ys, j + 1, hle, hgt => by
    have hy : y ≤ v := hle y (by simp)
    have ih := ins_split v ys j (fun z hz => hle z (by simp [hz])) (fun z hz => hgt z (by simpa using hz))
    simp only [ins, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    rw [ite_eq_right (by omega), ih]

/-- 整列済みなら、前から `j` 個はどれも `j - 1` 番目以下。 -/
theorem take_le_of_sorted {ys : List Int} (hys : SortedL ys) {j : Nat} (hj0 : 0 < j) (hj : j ≤ ys.length) :
    ∀ y ∈ ys.take j, y ≤ ys.getD (j - 1) 0 := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hlt : j < ys.length := by omega
  have ht : ys.take (j + 1) = ys.take j ++ [ys.getD j 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hs : SortedL (ys.take (j + 1)) := hys.sublist (List.take_sublist _ _)
  rw [ht] at hs ⊢
  intro y hy
  simp only [Nat.add_sub_cancel]
  rcases List.mem_append.mp hy with hy | hy
  · exact (List.pairwise_append.mp hs).2.2 y hy _ (by simp)
  · simp only [List.mem_singleton] at hy; omega

/-- 前の `j` 個と後ろを分けた列の `j - 1` 番目は、前の部分の `j - 1` 番目。 -/
theorem getD_take_append {ys ws : List Int} {j : Nat} (hj0 : 0 < j) (hj : j ≤ ys.length) :
    (ys.take j ++ ws).getD (j - 1) 0 = ys.getD (j - 1) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j - 1 < (ys.take j).length by simp; omega),
    show j - 1 < j by omega]

/-- 1つ後ろへずらした列: `j` 番目に `j - 1` 番目の値を書くと、境目が1つ前に動く。 -/
theorem shift_back {ys rest : List Int} {j : Nat} (hj0 : 0 < j) (hj : j ≤ ys.length) :
    ys.take j ++ ys.getD (j - 1) 0 :: (ys.drop j ++ rest) =
      ys.take (j - 1) ++ ys.getD (j - 1) 0 :: (ys.drop (j - 1) ++ rest) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hlt : j < ys.length := by omega
  have hdrop : ys.drop j = ys.getD j 0 :: ys.drop (j + 1) := by
    rw [List.drop_eq_getElem_cons hlt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have htake : ys.take (j + 1) = ys.take j ++ [ys.getD j 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp only [Nat.add_sub_cancel, htake, hdrop, List.append_assoc, List.cons_append, List.nil_append]

/-- **`insertion_sort(a)` の仕様**: `a` が整数の配列 `xs` なら、番地 `a` の配列をその場で `isort xs` にし、同じ配列を返す。
ローカル変数・出力・ほかの番地は変えない。Spinel モードでは長さが int64 に収まること。while の上限（fuel）は長さより大きいこと。

外の while の不変条件は「`i` 回目の前は、前の `i` 個が整列済み（`isort (xs.take i) ++ xs.drop i`）」。
中の while の不変条件は「前の `j` 個はそのまま、`j` 番目は空き（値 `X` は何でもよい）、その後ろは `v` より大きい」。 -/
theorem insertion_sort_call (xs : List Int) (a k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints xs)) (hlen : Fits c.mode xs.length) (hfuel : xs.length < c.fuel) :
    ∃ st', table ms (k + 1) "insertion_sort" [.ref "Array" a] c st = (.ok (.ref "Array" a), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.heap = st.heap.set a (.arr (ints (isort xs))) := by
  have hf : ∀ z : Int, 0 ≤ z → z ≤ xs.length → Fits c.mode z := by
    intro z h0 h1
    rcases hlen with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr ⟨by unfold int64Min; omega, by omega⟩
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hal := arrGet_lt ha
  suffices hb : ∃ st2, ArrayMutate.Code.«insertion_sort» (table ms k) c { st with env := [("a", .ref "Array" a)] } =
      (.ok (.ref "Array" a), st2) ∧ st2.out = st.out ∧ st2.heap = st.heap.set a (.arr (ints (isort xs))) by
    obtain ⟨st2, h2, ho, hh⟩ := hb
    refine ⟨{ st2 with env := st.env, frames := st.frames }, table_call (m := ArrayMutate.«insertion_sort») rfl rfl ?_,
      rfl, ho, hh⟩
    rw [ArrayMutate.Code.«insertion_sort_eq»]
    exact h2
  simp only [ArrayMutate.Code.«insertion_sort», RubyM.bind_run, bindO_ok, lit_run hc1, assign_run]
  generalize hW : whileM _ _ c _ = W
  let L : Nat → List Int := fun i => isort (xs.take i) ++ xs.drop i
  let P : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "a" = .ref "Array" a ∧
    ∃ i : Nat, s.env.lookup "i" = .int i ∧ 1 ≤ i ∧ (i ≤ xs.length ∨ i = 1) ∧
      s.heap = st.heap.set a (.arr (ints (L i)))
  let Q : St → Prop := fun s => s.out = st.out ∧ s.env.lookup "a" = .ref "Array" a ∧
      s.heap = st.heap.set a (.arr (ints (isort xs)))
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int i => (xs.length + 1 - i).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨rfl, by simp [Env.lookup_set_of_ne, Env.lookup_cons], 1, by simp [Env.lookup_set_self], Nat.le_refl _,
      .inr rfl, ?_⟩
    rcases xs with _ | ⟨x, xs⟩
    · simp [L, isort, heap_set_same ha]
    · simp [L, isort, ins, heap_set_same ha]
  case μ0 =>
    simp only [μ, Env.lookup_set_self]
    omega
  case step =>
    clear hW
    rintro s ⟨hout, hsa, i, hsi, hi1, hin, hheap⟩
    have hLl : (L i).length = xs.length := by simp [L, isort_length]; omega
    have hga : arrGet s.heap a = some (ints (L i)) := by rw [hheap]; exact arrGet_set_self hal _
    refine ⟨.bool (decide ((i : Int) < xs.length)), s, ?_, ?_, ?_⟩
    · simp only [rubym, hsa, hsi, dispatch_array, arr_size_run (h := hga) rfl, ints_length, hLl]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hlt : i < xs.length := by exact_mod_cast hc
      -- 外の while の1回分: 前の `i` 個 `ys` は整列済みで、次の値は `x`
      let ys := isort (xs.take i)
      let x := xs.getD i 0
      let rest := xs.drop (i + 1)
      have hys : SortedL ys := isort_sorted _
      have hyl : ys.length = i := by simp [ys, isort_length]; omega
      have hdrop : xs.drop i = x :: rest := by
        rw [List.drop_eq_getElem_cons hlt]; simp [x, rest, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have htake : xs.take (i + 1) = xs.take i ++ [x] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]; simp [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have hLi : L i = ys ++ x :: rest := by simp only [L, hdrop, ys]
      rw [hLi] at hga hheap
      have hix : arrIndex (ints (ys ++ x :: rest)) (i : Int) = .int x := by
        rw [arrIndex_ints _ (by simp; omega), ← hyl, getD_mid]
      let s1 : St := { s with env := (s.env.set "v" (.int x)).set "j" (.int i) }
      simp only [RubyM.bind_run, bindO_ok, var_run, hsa, hsi, dispatch_array, arr_index_run (h := hga) rfl, hix, assign_run,
        Env.lookup_set_of_ne _ _ (show "i" ≠ "v" by decide)]
      generalize hW2 : whileM _ _ c _ = W2
      let E : Env := s.env.set "v" (.int x)
      let P2 : St → Prop := fun t => t.out = s.out ∧ (∀ y, y ≠ "j" → t.env.lookup y = E.lookup y) ∧
        ∃ j : Nat, j ≤ i ∧ t.env.lookup "j" = .int j ∧ (∀ y ∈ ys.drop j, x < y) ∧
          ∃ X, t.heap = s.heap.set a (.arr (ints (ys.take j ++ X :: (ys.drop j ++ rest))))
      let Q2 : St → Prop := fun t => t.out = s.out ∧ (∀ y, y ≠ "j" → t.env.lookup y = E.lookup y) ∧
        ∃ j : Nat, j ≤ i ∧ t.env.lookup "j" = .int j ∧ ins x ys = ys.take j ++ x :: ys.drop j ∧
          ∃ X, t.heap = s.heap.set a (.arr (ints (ys.take j ++ X :: (ys.drop j ++ rest))))
      let μ2 : St → Nat := fun t => match t.env.lookup "j" with
        | .int j => j.toNat
        | _ => 0
      have hEa : E.lookup "a" = .ref "Array" a := by simp [E, Env.lookup_set_of_ne, hsa]
      have hEv : E.lookup "v" = .int x := by simp [E, Env.lookup_set_self]
      have hEi : E.lookup "i" = .int i := by simp [E, Env.lookup_set_of_ne, hsi]
      have hres2 := whileM_inv_eq hW2 P2 Q2 μ2 ?istep ?ip0 ?iμ0
      case ip0 =>
        refine ⟨rfl, fun y hy => by rw [Env.lookup_set_of_ne _ _ hy], i, Nat.le_refl _, by simp [Env.lookup_set_self],
          by simp [← hyl], x, ?_⟩
        simp [← hyl, heap_set_same hga]
      case iμ0 =>
        simp only [μ2, Env.lookup_set_self]
        omega
      case istep =>
        clear hW2
        rintro t ⟨htout, htenv, j, hji, htj, hgt, X, htheap⟩
        have hta := htenv "a" (by decide)
        have htv := htenv "v" (by decide)
        rw [hEa] at hta
        rw [hEv] at htv
        have hga2 : arrGet t.heap a = some (ints (ys.take j ++ X :: (ys.drop j ++ rest))) := by
          rw [htheap]; exact arrGet_set_self (arrGet_lt hga) _
        by_cases hj0 : j = 0
        · subst hj0
          refine ⟨.bool false, t, ?_, fun h => by simp [truthy_bool] at h, fun _ => ?_⟩
          · simp [rubym, htj, lit_run hc0]
          · exact ⟨htout, htenv, 0, by omega, htj, ins_split x ys 0 (by simp) hgt, X, htheap⟩
        · have hy := getD_take_append (ws := X :: (ys.drop j ++ rest)) (show 0 < j by omega) (show j ≤ ys.length by omega)
          let y := ys.getD (j - 1) 0
          have hiy : arrIndex (ints (ys.take j ++ X :: (ys.drop j ++ rest))) ((j : Int) - 1) = .int y := by
            rw [show (j : Int) - 1 = ((j - 1 : Nat) : Int) by omega, arrIndex_ints _ (by simp; omega), hy]
          have hsub : Fits c.mode ((j : Int) - 1) := hf _ (by omega) (by omega)
          refine ⟨.bool (decide (y > x)), t, ?_, ?_, ?_⟩
          · simp [rubym, htj, lit_run hc0, lit_run hc1, evalBinOp_sub hsub, hta, htv,
              dispatch_array, arr_index_run (h := hga2), hiy, hj0]
          · intro hc
            simp only [truthy_bool, decide_eq_true_eq] at hc
            have hset : arrSet (ints (ys.take j ++ X :: (ys.drop j ++ rest))) (j : Int) (.int y) =
                .ok (ints (ys.take (j - 1) ++ y :: (ys.drop (j - 1) ++ rest))) := by
              rw [arrSet_ints _ (by simp; omega)]
              have hl : (ys.take j).length = j := by simp; omega
              rw [← shift_back (show 0 < j by omega) (show j ≤ ys.length by omega)]
              congr 2
              rw [List.set_append_right _ _ (by omega), hl]
              simp [y, List.getD_eq_getElem?_getD]
            let L2 : List Int := ys.take (j - 1) ++ y :: (ys.drop (j - 1) ++ rest)
            let t2 : St := ⟨t.env.set "j" (.int ((j : Int) - 1)), t.out, t.heap.set a (.arr (ints L2)), t.frames⟩
            refine ⟨.int ((j : Int) - 1), t2, ?_, ?_, ?_⟩
            · simp [rubym, htj, lit_run hc1, evalBinOp_sub hsub, hta, dispatch_array, arr_index_run (h := hga2), hiy,
                arr_set_run (h := hga2) (hs := hset)]
              rfl
            · refine ⟨htout, fun z hz => by simp [t2, Env.lookup_set_of_ne _ _ hz, htenv z hz], j - 1, by omega,
                by simp [t2, Env.lookup_set_self]; omega, ?_, y, by simp [t2, L2, htheap, List.set_set]⟩
              intro z hz
              rw [List.drop_eq_getElem_cons (show j - 1 < ys.length by omega)] at hz
              rcases List.mem_cons.mp hz with rfl | hz
              · simp [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j - 1 < ys.length by omega)] at hc
                exact hc
              · exact hgt z (by rwa [show j - 1 + 1 = j by omega] at hz)
            · simp only [μ2, t2, Env.lookup_set_self, htj]
              omega
          · intro hc
            simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
            refine ⟨htout, htenv, j, hji, htj, ins_split x ys j ?_ hgt, X, htheap⟩
            intro z hz
            have := take_le_of_sorted hys (show 0 < j by omega) (show j ≤ ys.length by omega) z hz
            omega
      -- 中の while のあと: 空いた `j` 番目に `v` を入れ、`i` を進める
      obtain ⟨t, rfl, htout, htenv, j, hji, htj, hins, X, htheap⟩ := hres2
      have hta := htenv "a" (by decide)
      have htv := htenv "v" (by decide)
      have hti := htenv "i" (by decide)
      rw [hEa] at hta
      rw [hEv] at htv
      rw [hEi] at hti
      have hga3 : arrGet t.heap a = some (ints (ys.take j ++ X :: (ys.drop j ++ rest))) := by
        rw [htheap]; exact arrGet_set_self (arrGet_lt hga) _
      have hset : arrSet (ints (ys.take j ++ X :: (ys.drop j ++ rest))) (j : Int) (.int x) = .ok (ints (ins x ys ++ rest)) := by
        rw [arrSet_ints _ (by simp; omega), hins]
        have hl : (ys.take j).length = j := by simp; omega
        congr 2
        rw [List.set_append_right _ _ (by omega), hl]
        simp
      have hadd : Fits c.mode ((i : Int) + 1) := hf _ (by omega) (by omega)
      let t3 : St := ⟨t.env.set "i" (.int ((i : Int) + 1)), t.out, t.heap.set a (.arr (ints (ins x ys ++ rest))), t.frames⟩
      refine ⟨.int ((i : Int) + 1), t3, ?_, ?_, ?_⟩
      · simp [bindO_ok, hta, htj, htv, hti, dispatch_array, arr_set_run (h := hga3) (hs := hset), lit_run hc1, rubym,
          evalBinOp_add hadd]
        rfl
      · refine ⟨by simp [t3, htout, hout], by simp [t3, Env.lookup_set_of_ne, hta], i + 1, by simp [t3, Env.lookup_set_self],
          by omega, .inl (by omega), ?_⟩
        simp only [t3, htheap, hheap, List.set_set, L, htake, isort_snoc]
        rfl
      · simp only [μ, t3, Env.lookup_set_self, hsi]
        omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
      have hge : xs.length ≤ i := by exact_mod_cast hc
      refine ⟨hout, hsa, ?_⟩
      rw [hheap]
      simp [L, List.take_of_length_le hge, List.drop_of_length_le hge]
  obtain ⟨s', rfl, hout, hsa, hheap⟩ := hres
  exact ⟨s', by simp only [rubym, hsa], hout, hheap⟩

/-- **性質**: `insertion_sort(a)` のあと、番地 `a` の配列は整列済み（`SortedL`）で、元の要素の並べ替え（`List.Perm`）。 -/
theorem insertion_sort_sorted (xs : List Int) (a k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints xs)) (hlen : Fits c.mode xs.length) (hfuel : xs.length < c.fuel) :
    ∃ ys st', table ms (k + 1) "insertion_sort" [.ref "Array" a] c st = (.ok (.ref "Array" a), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.heap = st.heap.set a (.arr (ints ys)) ∧
      SortedL ys ∧ ys.Perm xs := by
  obtain ⟨st', h, he, ho, hh⟩ := insertion_sort_call xs a k c st ha hlen hfuel
  exact ⟨isort xs, st', h, he, ho, hh, isort_sorted xs, isort_perm xs⟩

end SpinelSem.Specs.ArrayMutate

