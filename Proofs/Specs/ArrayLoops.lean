import SpinelSem.SpecSupport
import Proofs.Gen.ArrayLoops

/-!
# lib/array_loops.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayLoops.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayLoops.Code.<メソッド名>_eq`）は `Proofs/Gen/ArrayLoops.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayLoops

open SpinelSem SpinelSem.FromRuby

/-- **lib/array_loops.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayLoops.program =
      { stdout := "31\n9\n0\nnil\n-2\n4\n0\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 配列を while で回す

`sum_of` と `max_of` は、添字 `i` を 0（または 1）から `a.size` まで進める while で配列を読む。
仕様の証明は while の不変条件（`whileM_inv_eq`）で書く。不変条件は「`i` 番目までを読んだときの途中の値」で、
減っていく量は `a.size - i`。配列はヒープの番地 `a` にある整数の列 `xs`（`arrGet st.heap a = some (ints xs)`）として渡す。
-/

/-- 前から `i + 1` 個の和は、前から `i` 個の和に `i` 番目を足したもの。 -/
theorem sum_take_succ (xs : List Int) {i : Nat} (hi : i < xs.length) :
    (xs.take (i + 1)).sum = (xs.take i).sum + xs.getD i 0 := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- `sum_of` の本体: 番地 `a` の整数の配列 `xs` の和 `xs.sum` を返し、出力もヒープも変えない。
Spinel モードでは、途中の和（前から `i` 個の和）と長さが int64 に収まること。while の上限は長さより大きいこと。 -/
theorem sum_of_body (xs : List Int) (a : Nat) (c : Ctx) (call : Callee) (st : St)
    (ha : arrGet st.heap a = some (ints xs))
    (hsum : ∀ i, i ≤ xs.length → Fits c.mode (xs.take i).sum) (hlen : Fits c.mode xs.length)
    (hfuel : xs.length < c.fuel) :
    ∃ st', ArrayLoops.Code.«sum_of» call c { st with env := [("a", .ref "Array" a)] } =
      (.ok (.int xs.sum), st') ∧ st'.out = st.out ∧ st'.heap = st.heap := by
  have hf : ∀ z : Int, 0 ≤ z → z ≤ xs.length → Fits c.mode z := by
    intro z h0 h1
    rcases hlen with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr ⟨by unfold int64Min; omega, by omega⟩
  simp only [ArrayLoops.Code.«sum_of», RubyM.bind_run, bindO_ok, lit_run (hf 0 (by omega) (by omega)), assign_run]
  generalize hW : whileM _ _ c _ = W
  let P : St → Prop := fun s => s.out = st.out ∧ s.heap = st.heap ∧ s.env.lookup "a" = .ref "Array" a ∧
    ∃ i : Nat, i ≤ xs.length ∧ s.env.lookup "i" = .int i ∧ s.env.lookup "s" = .int (xs.take i).sum
  let Q : St → Prop := fun s => s.out = st.out ∧ s.heap = st.heap ∧ s.env.lookup "s" = .int xs.sum
  let μ : St → Nat := fun s => match s.env.lookup "i" with
    | .int i => (xs.length - i).toNat
    | _ => 0
  have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
  case p0 =>
    refine ⟨rfl, rfl, by simp [Env.lookup_set_of_ne, Env.lookup_cons], 0, by omega,
      by simp [Env.lookup_set_self], by simp [Env.lookup_set_of_ne, Env.lookup_set_self]⟩
  case μ0 =>
    simp only [μ, Env.lookup_set_self]
    omega
  case step =>
    clear hW
    rintro s ⟨hout, hheap, hsa, i, hil, hsi, hss⟩
    refine ⟨.bool (decide ((i : Int) < xs.length)), s, ?_, ?_, ?_⟩
    · simp only [rubym, hsi, hsa, dispatch_array, arr_size_run hheap ha, ints_length]
    · intro hc
      simp only [truthy_bool, decide_eq_true_eq] at hc
      have hlt : i < xs.length := by exact_mod_cast hc
      have hix : arrIndex (ints xs) (i : Int) = .int (xs.getD i 0) := arrIndex_ints xs hlt
      have hadd : Fits c.mode ((xs.take i).sum + xs.getD i 0) := by
        rw [← sum_take_succ xs hlt]; exact hsum (i + 1) (by omega)
      have hadd1 : Fits c.mode ((i : Int) + 1) := hf _ (by omega) (by omega)
      refine ⟨.int ((i : Int) + 1),
        { s with env := (s.env.set "s" (.int ((xs.take i).sum + xs.getD i 0))).set "i" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
      · simp only [rubym, hsi, hss, hsa, dispatch_array, arr_index_run hheap ha, hix, evalBinOp_add hadd,
          Env.lookup_set_of_ne _ _ (show "i" ≠ "s" by decide), lit_run (hf 1 (by omega) (by omega)),
          evalBinOp_add hadd1]
      · refine ⟨hout, hheap, by simp [Env.lookup_set_of_ne, hsa], i + 1, by omega, by simp [Env.lookup_set_self],
          by simp [Env.lookup_set_of_ne, Env.lookup_set_self, sum_take_succ xs hlt]⟩
      · simp only [μ, Env.lookup_set_self, hsi]
        omega
    · intro hc
      simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
      have hi : i = xs.length := by omega
      exact ⟨hout, hheap, by rw [hss, hi, List.take_length]⟩
  obtain ⟨s', rfl, hout, hheap, hss⟩ := hres
  exact ⟨s', by simp only [rubym, hss], hout, hheap⟩

/-- **`sum_of(a)` の仕様**: `a` が整数の配列 `xs` なら、`xs.sum` を返し、出力もヒープもローカル変数も変えない。
Spinel モードでは途中の和と長さが int64 に収まること（CRuby モードでは前提なし。`sum_of_call_cruby`）。
while の上限（fuel）は長さより大きいこと。 -/
theorem sum_of_call (xs : List Int) (a k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints xs))
    (hsum : ∀ i, i ≤ xs.length → Fits c.mode (xs.take i).sum) (hlen : Fits c.mode xs.length)
    (hfuel : xs.length < c.fuel) :
    table [ArrayLoops.«sum_of»] (k + 1) "sum_of" [.ref "Array" a] c st = (.ok (.int xs.sum), st) := by
  obtain ⟨st', h, hout, hheap⟩ := sum_of_body xs a c (table [ArrayLoops.«sum_of»] k) st ha hsum hlen hfuel
  refine table_call_pure st' (m := ArrayLoops.«sum_of») rfl rfl ?_ hout hheap
  rw [ArrayLoops.Code.«sum_of_eq»]
  exact h

/-- CRuby モード（多倍長の整数）では、どんな整数の配列でも `sum_of(a)` は `xs.sum` を返す。 -/
theorem sum_of_call_cruby (xs : List Int) (a k : Nat) (c : Ctx) (st : St) (hm : c.mode = .cruby)
    (ha : arrGet st.heap a = some (ints xs)) (hfuel : xs.length < c.fuel) :
    table [ArrayLoops.«sum_of»] (k + 1) "sum_of" [.ref "Array" a] c st = (.ok (.int xs.sum), st) :=
  sum_of_call xs a k c st ha (fun _ _ => .inl hm) (.inl hm) hfuel

/-- `max_of` の結果の仕様: 空なら nil、そうでなければ最大値（Lean の `List.max?`）。 -/
def maxOfSpec (xs : List Int) : Value :=
  match xs.max? with
  | none => .nil
  | some m => .int m

/-- 空でない配列の最大は、先頭から始めて `max` で畳み込んだもの。 -/
theorem maxOfSpec_of_ne_nil {xs : List Int} (h : xs ≠ []) : maxOfSpec xs = .int (xs.foldl max (xs.getD 0 0)) := by
  cases xs with
  | nil => exact absurd rfl h
  | cons y ys =>
    show (match (y :: ys).max? with | none => Value.nil | some m => .int m) = _
    rw [List.max?_cons']
    simp [Int.max_self]

/-- 前から `i + 1` 個の最大は、前から `i` 個の最大と `i` 番目の大きいほう。 -/
theorem foldl_max_take_succ (xs : List Int) (x0 : Int) {i : Nat} (hi : i < xs.length) :
    (xs.take (i + 1)).foldl max x0 = max ((xs.take i).foldl max x0) (xs.getD i 0) := by
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- `max_of` の本体: 番地 `a` の整数の配列 `xs` について、`maxOfSpec xs` を返し、出力もヒープも変えない。
Spinel モードでは長さが int64 に収まること。while の上限は長さより大きいこと。 -/
theorem max_of_body (xs : List Int) (a : Nat) (c : Ctx) (call : Callee) (st : St)
    (ha : arrGet st.heap a = some (ints xs)) (hlen : Fits c.mode xs.length) (hfuel : xs.length < c.fuel) :
    ∃ st', ArrayLoops.Code.«max_of» call c { st with env := [("a", .ref "Array" a)] } =
      (.ok (maxOfSpec xs), st') ∧ st'.out = st.out ∧ st'.heap = st.heap := by
  have hf : ∀ z : Int, 0 ≤ z → z ≤ xs.length → Fits c.mode z := by
    intro z h0 h1
    rcases hlen with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr ⟨by unfold int64Min; omega, by omega⟩
  have hf1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  have hf0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  by_cases hnil : xs = []
  · subst hnil
    refine ⟨{ st with env := [("a", .ref "Array" a)] }, ?_, rfl, rfl⟩
    simp [ArrayLoops.Code.«max_of», rubym, dispatch_array, arr_size_run (h := ha), lit_run hf0, maxOfSpec]
  · have hpos : 0 < xs.length := List.length_pos_iff.mpr hnil
    have hne : (xs.length : Int) ≠ 0 := by omega
    let x0 := xs.getD 0 0
    have hix0 : arrIndex (ints xs) 0 = .int x0 := by
      have h := arrIndex_ints xs (i := 0) hpos
      norm_cast at h
    simp only [ArrayLoops.Code.«max_of», RubyM.bind_run, bindO_ok, rubym, ↓reduceIte, dispatch_array, arr_size_run (h := ha),
      ints_length, lit_run hf0, hne, decide_false, truthy_bool, Bool.false_eq_true, arr_index_run (h := ha),
      hix0, assign_run, lit_run hf1]
    generalize hW : whileM _ _ c _ = W
    let P : St → Prop := fun s => s.out = st.out ∧ s.heap = st.heap ∧ s.env.lookup "a" = .ref "Array" a ∧
      ∃ i : Nat, 1 ≤ i ∧ i ≤ xs.length ∧ s.env.lookup "i" = .int i ∧ s.env.lookup "m" = .int ((xs.take i).foldl max x0)
    let Q : St → Prop := fun s => s.out = st.out ∧ s.heap = st.heap ∧ s.env.lookup "m" = .int (xs.foldl max x0)
    let μ : St → Nat := fun s => match s.env.lookup "i" with
      | .int i => (xs.length - i).toNat
      | _ => 0
    have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
    case p0 =>
      refine ⟨rfl, rfl, by simp [Env.lookup_set_of_ne, Env.lookup_cons], 1, by omega, by omega,
        by simp [Env.lookup_set_self], ?_⟩
      have h1 : xs.take 1 = [x0] := by
        cases xs with
        | nil => exact absurd rfl hnil
        | cons y ys => simp [x0]
      simp [Env.lookup_set_of_ne, Env.lookup_set_self, h1]
    case μ0 =>
      simp only [μ, Env.lookup_set_self]
      omega
    case step =>
      clear hW
      rintro s ⟨hout, hheap, hsa, i, hi1, hil, hsi, hsm⟩
      refine ⟨.bool (decide ((i : Int) < xs.length)), s, ?_, ?_, ?_⟩
      · simp only [rubym, hsi, hsa, dispatch_array, arr_size_run hheap ha, ints_length]
      · intro hc
        simp only [truthy_bool, decide_eq_true_eq] at hc
        have hlt : i < xs.length := by exact_mod_cast hc
        have hix : arrIndex (ints xs) (i : Int) = .int (xs.getD i 0) := arrIndex_ints xs hlt
        have hadd1 : Fits c.mode ((i : Int) + 1) := hf _ (by omega) (by omega)
        have hstep := foldl_max_take_succ xs x0 hlt
        by_cases hgt : xs.getD i 0 > (xs.take i).foldl max x0
        · refine ⟨.int ((i : Int) + 1),
            { s with env := (s.env.set "m" (.int (xs.getD i 0))).set "i" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
          · simp only [rubym, hsi, hsm, hsa, dispatch_array, arr_index_run hheap ha, hix, evalBinOp_gt, hgt,
              decide_true, truthy_bool, ite_true, Env.lookup_set_of_ne _ _ (show "i" ≠ "m" by decide),
              lit_run hf1, evalBinOp_add hadd1]
          · refine ⟨hout, hheap, by simp [Env.lookup_set_of_ne, hsa], i + 1, by omega, by omega, by simp [Env.lookup_set_self],
              by rw [hstep, Int.max_eq_right (Int.le_of_lt hgt)]; simp [Env.lookup_set_of_ne, Env.lookup_set_self]⟩
          · simp only [μ, Env.lookup_set_self, hsi]
            omega
        · refine ⟨.int ((i : Int) + 1), { s with env := s.env.set "i" (.int ((i : Int) + 1)) }, ?_, ?_, ?_⟩
          · simp only [rubym, hsi, hsm, hsa, dispatch_array, arr_index_run hheap ha, hix, evalBinOp_gt, hgt,
              decide_false, truthy_bool, Bool.false_eq_true, ite_false, lit_run hf1, evalBinOp_add hadd1]
          · refine ⟨hout, hheap, by simp [Env.lookup_set_of_ne, hsa], i + 1, by omega, by omega, by simp [Env.lookup_set_self],
              by rw [hstep, Int.max_eq_left (Int.not_lt.mp hgt)]; simp [Env.lookup_set_of_ne, hsm]⟩
          · simp only [μ, Env.lookup_set_self, hsi]
            omega
      · intro hc
        simp only [truthy_bool, decide_eq_false_iff_not, Int.not_lt] at hc
        have hi : i = xs.length := by omega
        exact ⟨hout, hheap, by rw [hsm, hi, List.take_length]⟩
    obtain ⟨s', rfl, hout, hheap, hsm⟩ := hres
    refine ⟨s', ?_, hout, hheap⟩
    simp only [rubym, hsm, maxOfSpec_of_ne_nil hnil, x0]

/-- **`max_of(a)` の仕様**: `a` が整数の配列 `xs` なら、`maxOfSpec xs`（空なら nil、そうでなければ最大値）を返し、
出力もヒープもローカル変数も変えない。比べるだけで足し算は添字にしか使わないので、Spinel モードの前提は長さが int64 に収まることだけ。
while の上限（fuel）は長さより大きいこと。 -/
theorem max_of_call (xs : List Int) (a k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints xs)) (hlen : Fits c.mode xs.length) (hfuel : xs.length < c.fuel) :
    table [ArrayLoops.«max_of»] (k + 1) "max_of" [.ref "Array" a] c st = (.ok (maxOfSpec xs), st) := by
  obtain ⟨st', h, hout, hheap⟩ := max_of_body xs a c (table [ArrayLoops.«max_of»] k) st ha hlen hfuel
  refine table_call_pure st' (m := ArrayLoops.«max_of») rfl rfl ?_ hout hheap
  rw [ArrayLoops.Code.«max_of_eq»]
  exact h

/-- **性質**: 空でない整数の配列なら、`max_of(a)` は配列の要素 `r` を返し、どの要素も `r` 以下。空なら nil を返す。 -/
theorem max_of_is_max (xs : List Int) (a k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints xs)) (hlen : Fits c.mode xs.length) (hfuel : xs.length < c.fuel) :
    (xs = [] → table [ArrayLoops.«max_of»] (k + 1) "max_of" [.ref "Array" a] c st = (.ok .nil, st)) ∧
    (xs ≠ [] → ∃ r, table [ArrayLoops.«max_of»] (k + 1) "max_of" [.ref "Array" a] c st = (.ok (.int r), st) ∧
      r ∈ xs ∧ ∀ y ∈ xs, y ≤ r) := by
  rw [max_of_call xs a k c st ha hlen hfuel]
  refine ⟨fun h => by subst h; rfl, fun h => ?_⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_ne_nil h)
  refine ⟨r, by simp [maxOfSpec, hr], (List.max?_eq_some_iff.mp hr).1, (List.max?_eq_some_iff.mp hr).2⟩

/-!
### 配列を each で回す

`count_at_least` は `a.each do |x| ... end` のブロックで外のローカル変数 `n` を書き換える。
仕様の証明は配列の each の不変条件（`each_arr_inv`）で書き、「`i` 回目のブロックを呼んだあとの状態」を `S i` として決める。
-/

/-- 前から `i` 個のうち `t` 以上のものの数。 -/
def countGe (t : Int) (xs : List Int) : Nat := xs.countP (fun x => decide (t ≤ x))

theorem countGe_take_succ (t : Int) (xs : List Int) {i : Nat} (hi : i < xs.length) :
    countGe t (xs.take (i + 1)) = countGe t (xs.take i) + if t ≤ xs[i] then 1 else 0 := by
  simp only [countGe]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.countP_append]
  by_cases h : t ≤ xs[i] <;> simp [h]

theorem countGe_le (t : Int) (xs : List Int) : countGe t xs ≤ xs.length := List.countP_le_length

/-- **`count_at_least(a, t)` の仕様**: `a` が整数の配列 `xs` なら、`t` 以上の要素の数を返し、出力もヒープもローカル変数も変えない。
Spinel モードでは長さが int64 に収まること。each の上限（fuel）は長さより大きいこと。 -/
theorem count_at_least_call (xs : List Int) (t : Int) (a k : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap a = some (ints xs)) (hlen : Fits c.mode xs.length) (hfuel : xs.length < c.fuel) :
    table [ArrayLoops.«count_at_least»] (k + 1) "count_at_least" [.ref "Array" a, .int t] c st =
      (.ok (.int (countGe t xs)), st) := by
  have hf : ∀ z : Int, 0 ≤ z → z ≤ xs.length → Fits c.mode z := by
    intro z h0 h1
    rcases hlen with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr ⟨by unfold int64Min; omega, by omega⟩
  have hc0 : Fits c.mode 0 := hf 0 (by omega) (by omega)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  let S : Nat → St := fun i =>
    { env := [("n", .int (countGe t (xs.take i))), ("a", .ref "Array" a), ("t", .int t)],
      out := st.out, heap := st.heap, frames := st.frames }
  let body : RubyM Value := do
    if (← binop .ge (← var "x") (← var "t")).truthy then
      assign "n" (← binop .add (← var "n") (← lit 1))
    else
      pure .nil
  have hE : sendBlock (table [ArrayLoops.«count_at_least»] k) (.ref "Array" a) "each" [] (blockM ["x"] ["x"] body) c (S 0) =
      (.ok (.ref "Array" a), S xs.length) := by
    let blk : List Value → St → Outcome Value := fun ws s => (blockM ["x"] ["x"] body).run ws c s
    have hstep : ∀ i (hi : i < (ints xs).length) (s : St), s = S i → ∃ v s',
        blk [(ints xs)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
      intro i hi s hs
      subst hs
      simp only [ints_length] at hi
      have hcnt := countGe_take_succ t xs hi
      by_cases hge : t ≤ xs[i]
      · have hadd : Fits c.mode ((countGe t (xs.take i) : Int) + 1) := by
          have h1 := countGe_le t (xs.take i)
          simp only [List.length_take] at h1
          exact hf _ (by omega) (by omega)
        refine ⟨.int ((countGe t (xs.take i) : Int) + 1), S (i + 1), ?_, rfl⟩
        simp [List.lookup, blk, body, S, ints, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym,
          Env.lookup_cons, evalBinOp_add hadd, lit_run hc1, hcnt, hge]
      · refine ⟨.nil, S (i + 1), ?_, rfl⟩
        simp [List.lookup, blk, body, S, ints, blockM, Block.run, blockO, bindParams, restoreVars, Env.set, rubym,
          Env.lookup_cons, hcnt, hge]
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ints xs) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; exact ha) hstep (by simpa using hfuel) rfl
    simp only [ints_length] at hs'
    rw [sendBlock_array, ← hs']; exact h
  refine table_call_pure (m := ArrayLoops.«count_at_least») (S xs.length) rfl rfl ?_ rfl
  rw [ArrayLoops.Code.«count_at_least_eq»]
  have hs0 : St.mk (Env.set (["a", "t"].zip [Value.ref "Array" a, .int t]) "n" (.int 0)) st.out st.heap st.frames = S 0 := by
    simp [S, Env.set, countGe]
  have hp : ArrayLoops.«count_at_least».params = ["a", "t"] := rfl
  simp only [ArrayLoops.Code.«count_at_least», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  have hv : var "a" c (S 0) = (.ok (.ref "Array" a), S 0) := by simp [var_run, S, Env.lookup_cons]
  rw [hs0, hv, bindO_ok]
  erw [hE]
  simp [rubym, S, List.take_length]

end SpinelSem.Specs.ArrayLoops
