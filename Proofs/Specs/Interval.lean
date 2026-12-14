import SpinelSem.SpecSupport
import Proofs.Gen.Interval
import SpinelSem.StructLemmas
import SpinelSem.LogicLemmas

/-!
# lib/interval.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Interval.Code.<メソッド名>`）と、
それが評価器と一致すること（`Interval.Code.<メソッド名>_eq`）は `Proofs/Gen/Interval.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Interval

open SpinelSem SpinelSem.FromRuby

/-- **lib/interval.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Interval.program =
      { stdout := "true\nfalse\n4\n#<struct Interval lo=13, hi=17>\ntrue\n#<struct Interval lo=2, hi=30>\n28\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-!
### Struct の値をメソッドで書き換える

`Interval = Struct.new(:lo, :hi) do ... end` のオブジェクトはヒープに置かれ、メンバーの値をフィールド `@lo`・`@hi` に持つ。
メンバーの読み出し `lo` と書き込み `self.lo = ...` は `Struct.new` が作るメソッドの呼び出しで、
spinelean の `struct_reader_call`・`struct_writer_call` がフィールドの読み書きにする。

区間は「番地 `a` のオブジェクトのメンバーが `lo`・`hi`」（`IntervalAt st.heap a lo hi`）として渡す。
メソッドを呼んだあとの状態は `Changed st st' a lo' hi'` で書く: ローカル変数と出力は同じ、番地 `a` のメンバーが
`lo'`・`hi'` になり、ほかの番地は変わらない。

前提: Spinel モードでは計算した値が int64 に収まる（`Fits c.mode`）。
-/

/-- `Interval` を定義した後のメソッド表（`Struct.new` が作る `lo`・`lo=` などを含む）。 -/
abbrev ms : Methods := Interval.«Interval».methodsIn []

/-- 番地 `a` の区間のメンバーが `lo`・`hi`。 -/
def IntervalAt (h : Heap) (a : Nat) (lo hi : Int) : Prop :=
  ∃ fs, fieldsGet h a = some fs ∧ Env.lookup fs "@lo" = .int lo ∧ Env.lookup fs "@hi" = .int hi

/-- 呼ぶ前 `st` と呼んだあと `st'` の関係: 番地 `a` の区間が `[lo, hi]` になり、ローカル変数・出力・ほかの番地は変わらない。 -/
def Changed (st st' : St) (a : Nat) (lo hi : Int) : Prop :=
  st'.env = st.env ∧ st'.out = st.out ∧ st'.heap.length = st.heap.length ∧ IntervalAt st'.heap a lo hi ∧
    ∀ q, q ≠ a → st'.heap[q]? = st.heap[q]?

/-- `cover!(x)` の仕様: 新しい `[lo, hi]`。 -/
def coverSpec (lo hi x : Int) : Int × Int :=
  if x < lo then (x, hi) else if x > hi then (lo, x) else (lo, hi)

theorem reader_lo {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} (hg : fieldsGet st.heap a = some fs) :
    table ms (k + 1) (methodKey "Interval" "lo") [.ref "Interval" a] c st = (.ok (Env.lookup fs "@lo"), st) :=
  struct_reader_call (x := "lo") rfl hg

theorem reader_hi {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} (hg : fieldsGet st.heap a = some fs) :
    table ms (k + 1) (methodKey "Interval" "hi") [.ref "Interval" a] c st = (.ok (Env.lookup fs "@hi"), st) :=
  struct_reader_call (x := "hi") rfl hg

theorem writer_lo {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} {v : Value}
    (hg : fieldsGet st.heap a = some fs) :
    table ms (k + 1) (methodKey "Interval" "lo=") [.ref "Interval" a, v] c st =
      (.ok v, st.setHeap a (.fields (Env.set fs "@lo" v))) :=
  struct_writer_call (x := "lo") rfl hg

theorem writer_hi {k : Nat} {c : Ctx} {st : St} {a : Nat} {fs : List (String × Value)} {v : Value}
    (hg : fieldsGet st.heap a = some fs) :
    table ms (k + 1) (methodKey "Interval" "hi=") [.ref "Interval" a, v] c st =
      (.ok v, st.setHeap a (.fields (Env.set fs "@hi" v))) :=
  struct_writer_call (x := "hi") rfl hg

/-- メソッドの本体を、`self` が番地 `a` の区間で、引数 `x` を持つ状態で始める。 -/
theorem self_run {c : Ctx} {T : St} {a : Nat} {x : String} {v : Value} (hT : T.env = [(selfKey, .ref "Interval" a), (x, v)]) :
    selfVal c T = (.ok (.ref "Interval" a), T) := by
  simp [selfVal, evalSelf, hT, liftE, selfKey]

theorem arg_run {c : Ctx} {T : St} {a : Nat} {x : String} {v : Value} (hT : T.env = [(selfKey, .ref "Interval" a), (x, v)])
    (hx : x ≠ selfKey := by decide) :
    var x c T = (.ok v, T) := by
  rw [var_run, hT]; simp [Env.lookup_cons, selfKey] at hx ⊢; exact fun h => absurd h hx

/-- **`include?(x)` の仕様**: `lo ≤ x ∧ x ≤ hi` を返す（状態は変えない）。 -/
theorem include_call (a k : Nat) (lo hi x : Int) (c : Ctx) (st : St) (hI : IntervalAt st.heap a lo hi) :
    table ms (k + 2) (methodKey "Interval" "include?") [.ref "Interval" a, .int x] c st =
      (.ok (.bool (decide (lo ≤ x ∧ x ≤ hi))), st) := by
  obtain ⟨fs, hf, hlo, hhi⟩ := hI
  let S : St := { st with env := [(selfKey, .ref "Interval" a), ("x", .int x)] }
  have hS : S.env = [(selfKey, .ref "Interval" a), ("x", .int x)] := rfl
  refine table_call_pure S rfl rfl ?_ rfl rfl
  show denote (table ms (k + 1)) Interval.Interval.«include?».body c S = _
  rw [Interval.Code.Interval.«include?_eq»]
  simp only [Interval.Code.Interval.«include?», RubyM.bind_run, andM_run, self_run hS, arg_run hS, bindO_ok,
    dispatch_ref (cls := "Interval") (f := "lo") _ _ (by simp) (by simp) (by simp),
    dispatch_ref (cls := "Interval") (f := "hi") _ _ (by simp) (by simp) (by simp),
    reader_lo (st := S) hf, reader_hi (st := S) hf, hlo, hhi, binop_int, evalBinOp_le, liftE_ok, truthy_bool]
  by_cases h1 : lo ≤ x <;> simp [h1]

/-- **`width` の仕様**: `hi - lo` を返す（状態は変えない）。 -/
theorem width_call (a k : Nat) (lo hi : Int) (c : Ctx) (st : St) (hI : IntervalAt st.heap a lo hi)
    (hfit : Fits c.mode (hi - lo)) :
    table ms (k + 2) (methodKey "Interval" "width") [.ref "Interval" a] c st = (.ok (.int (hi - lo)), st) := by
  obtain ⟨fs, hf, hlo, hhi⟩ := hI
  let S : St := { st with env := [(selfKey, .ref "Interval" a)] }
  have hself : selfVal c S = (.ok (.ref "Interval" a), S) := by simp [S, selfVal, evalSelf, liftE, selfKey]
  refine table_call_pure S rfl rfl ?_ rfl rfl
  show denote (table ms (k + 1)) Interval.Interval.«width».body c S = _
  rw [Interval.Code.Interval.«width_eq»]
  simp only [Interval.Code.Interval.«width», RubyM.bind_run, hself, bindO_ok,
    dispatch_ref (cls := "Interval") (f := "lo") _ _ (by simp) (by simp) (by simp),
    dispatch_ref (cls := "Interval") (f := "hi") _ _ (by simp) (by simp) (by simp),
    reader_lo (st := S) hf, reader_hi (st := S) hf, hlo, hhi, binop_int, evalBinOp_sub hfit, liftE_ok]

/-- メンバーを書き換えた状態は、書き換えた番地のほかは変わらない。 -/
theorem changed_set {st : St} {a : Nat} {fs : List (String × Value)} (hf : fieldsGet st.heap a = some fs) {lo hi : Int}
    (fs' : List (String × Value)) (hlo : Env.lookup fs' "@lo" = .int lo) (hhi : Env.lookup fs' "@hi" = .int hi) :
    Changed st { st with heap := st.heap.set a (.fields fs') } a lo hi := by
  have hal := fieldsGet_lt hf
  refine ⟨rfl, rfl, by simp, ⟨fs', fieldsGet_set_self hal _, hlo, hhi⟩, ?_⟩
  intro q hq
  simp [Ne.symm hq]

/-- **`shift!(d)` の仕様**: 区間を `[lo + d, hi + d]` にずらして、自分自身を返す。 -/
theorem shift_call (a k : Nat) (lo hi d : Int) (c : Ctx) (st : St) (hI : IntervalAt st.heap a lo hi)
    (h1 : Fits c.mode (lo + d)) (h2 : Fits c.mode (hi + d)) :
    ∃ st', table ms (k + 2) (methodKey "Interval" "shift!") [.ref "Interval" a, .int d] c st =
      (.ok (.ref "Interval" a), st') ∧ Changed st st' a (lo + d) (hi + d) := by
  obtain ⟨fs, hf, hlo, hhi⟩ := hI
  have hal := fieldsGet_lt hf
  obtain ⟨fs1, hfs1⟩ : ∃ f, f = Env.set fs "@lo" (.int (lo + d)) := ⟨_, rfl⟩
  obtain ⟨fs2, hfs2⟩ : ∃ f, f = Env.set fs1 "@hi" (.int (hi + d)) := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : St, S = { st with env := [(selfKey, .ref "Interval" a), ("d", .int d)] } := ⟨_, rfl⟩
  have hS : S.env = [(selfKey, .ref "Interval" a), ("d", .int d)] := by rw [hSd]
  have hSh : S.heap = st.heap := by rw [hSd]
  obtain ⟨S1, hS1d⟩ : ∃ T : St, T = S.setHeap a (.fields fs1) := ⟨_, rfl⟩
  have hS1 : S1.env = [(selfKey, .ref "Interval" a), ("d", .int d)] := by rw [hS1d]; exact hS
  have hg0 : fieldsGet S.heap a = some fs := by rw [hSh]; exact hf
  have hg1 : fieldsGet S1.heap a = some fs1 := by rw [hS1d, St.setHeap, hSh]; exact fieldsGet_set_self hal _
  have hhi1 : Env.lookup fs1 "@hi" = .int hi := by rw [hfs1, Env.lookup_set_of_ne _ _ (by decide)]; exact hhi
  have wlo := writer_lo (k := k) (c := c) (v := .int (lo + d)) hg0
  rw [← hfs1, ← hS1d] at wlo
  have hS2 : (S1.setHeap a (.fields fs2)).env = [(selfKey, .ref "Interval" a), ("d", .int d)] := hS1
  have hS0 : ({ st with env := [(selfKey, .ref "Interval" a), ("d", .int d)] } : St) = S := hSd.symm
  refine ⟨_, table_call (st2 := S1.setHeap a (.fields fs2)) rfl rfl ?_ rfl, ?_⟩
  · show denote (table ms (k + 1)) Interval.Interval.«shift!».body c { st with env := [(selfKey, .ref "Interval" a), ("d", .int d)] } = _
    rw [hS0, Interval.Code.Interval.«shift!_eq»]
    simp only [Interval.Code.Interval.«shift!», RubyM.bind_run, self_run hS, arg_run hS, self_run hS1, arg_run hS1,
      self_run hS2, bindO_ok,
      dispatch_ref (cls := "Interval") (f := "lo") _ _ (by simp) (by simp) (by simp),
      dispatch_ref (cls := "Interval") (f := "hi") _ _ (by simp) (by simp) (by simp),
      dispatch_ref (cls := "Interval") (f := "lo=") _ _ (by simp) (by simp) (by simp),
      dispatch_ref (cls := "Interval") (f := "hi=") _ _ (by simp) (by simp) (by simp),
      reader_lo hg0, hlo, binop_int, evalBinOp_add h1, liftE_ok, wlo,
      reader_hi hg1, hhi1, evalBinOp_add h2, writer_hi hg1, ← hfs2]
  · have hst : ({ S1.setHeap a (.fields fs2) with env := st.env, frames := st.frames } : St) =
        { st with heap := st.heap.set a (.fields fs2) } := by
      rw [hS1d, hSd]; simp [St.setHeap, List.set_set]
    rw [hst]
    refine changed_set hf fs2 ?_ ?_
    · rw [hfs2, Env.lookup_set_of_ne _ _ (by decide), hfs1, Env.lookup_set_self]
    · rw [hfs2, Env.lookup_set_self]

/-- **`cover!(x)` の仕様**: 区間を `x` を含むように広げて（`coverSpec`）、自分自身を返す。 -/
theorem cover_call (a k : Nat) (lo hi x : Int) (c : Ctx) (st : St) (hI : IntervalAt st.heap a lo hi) :
    ∃ st', table ms (k + 2) (methodKey "Interval" "cover!") [.ref "Interval" a, .int x] c st =
      (.ok (.ref "Interval" a), st') ∧ Changed st st' a (coverSpec lo hi x).1 (coverSpec lo hi x).2 := by
  obtain ⟨fs, hf, hlo, hhi⟩ := hI
  have hal := fieldsGet_lt hf
  let S : St := { st with env := [(selfKey, .ref "Interval" a), ("x", .int x)] }
  have hS : S.env = [(selfKey, .ref "Interval" a), ("x", .int x)] := rfl
  have hSS : ∀ fs' : List (String × Value), (S.setHeap a (.fields fs')).env = [(selfKey, .ref "Interval" a), ("x", .int x)] :=
    fun _ => rfl
  have hbody : ∀ fs' : List (String × Value) , ∀ st2 : St,
      denote (table ms (k + 1)) Interval.Interval.«cover!».body c S = (.ok (.ref "Interval" a), st2) →
      st2 = S.setHeap a (.fields fs') → Env.lookup fs' "@lo" = .int (coverSpec lo hi x).1 →
      Env.lookup fs' "@hi" = .int (coverSpec lo hi x).2 →
      ∃ st', table ms (k + 2) (methodKey "Interval" "cover!") [.ref "Interval" a, .int x] c st =
        (.ok (.ref "Interval" a), st') ∧ Changed st st' a (coverSpec lo hi x).1 (coverSpec lo hi x).2 := by
    intro fs' st2 hb he hl hh
    subst he
    exact ⟨_, table_call rfl rfl hb, changed_set hf fs' hl hh⟩
  rw [Interval.Code.Interval.«cover!_eq»] at hbody
  by_cases hx1 : x < lo
  · refine hbody (Env.set fs "@lo" (.int x)) _ ?_ rfl ?_ ?_
    · simp only [Interval.Code.Interval.«cover!», RubyM.bind_run, self_run hS, arg_run hS, bindO_ok,
        dispatch_ref (cls := "Interval") (f := "lo") _ _ (by simp) (by simp) (by simp),
        dispatch_ref (cls := "Interval") (f := "lo=") _ _ (by simp) (by simp) (by simp),
        reader_lo (st := S) hf, hlo, binop_int, evalBinOp_lt, liftE_ok, truthy_bool, decide_eq_true hx1, ite_true,
        writer_lo (st := S) hf]
      exact self_run (hSS _)
    · simp [coverSpec, hx1, Env.lookup_set_self]
    · rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [coverSpec, hx1, hhi]
  · by_cases hx2 : x > hi
    · refine hbody (Env.set fs "@hi" (.int x)) _ ?_ rfl ?_ ?_
      · simp only [Interval.Code.Interval.«cover!», RubyM.bind_run, self_run hS, arg_run hS, bindO_ok,
          dispatch_ref (cls := "Interval") (f := "lo") _ _ (by simp) (by simp) (by simp),
          dispatch_ref (cls := "Interval") (f := "hi") _ _ (by simp) (by simp) (by simp),
          dispatch_ref (cls := "Interval") (f := "hi=") _ _ (by simp) (by simp) (by simp),
          reader_lo (st := S) hf, reader_hi (st := S) hf, hlo, hhi, binop_int, evalBinOp_lt, evalBinOp_gt, liftE_ok,
          truthy_bool, decide_eq_false hx1, decide_eq_true hx2, ite_true, Bool.false_eq_true, ite_false,
          writer_hi (st := S) hf]
        exact self_run (hSS _)
      · rw [Env.lookup_set_of_ne _ _ (by decide)]; simp [coverSpec, hx1, hx2, hlo]
      · simp [coverSpec, hx1, hx2, Env.lookup_set_self]
    · refine ⟨st, table_call_pure S rfl rfl ?_ rfl rfl, ?_⟩
      · show denote (table ms (k + 1)) Interval.Interval.«cover!».body c S = _
        rw [Interval.Code.Interval.«cover!_eq»]
        simp only [Interval.Code.Interval.«cover!», RubyM.bind_run, self_run hS, arg_run hS, bindO_ok,
          dispatch_ref (cls := "Interval") (f := "lo") _ _ (by simp) (by simp) (by simp),
          dispatch_ref (cls := "Interval") (f := "hi") _ _ (by simp) (by simp) (by simp),
          reader_lo (st := S) hf, reader_hi (st := S) hf, hlo, hhi, binop_int, evalBinOp_lt, evalBinOp_gt, liftE_ok,
          truthy_bool, decide_eq_false hx1, decide_eq_false hx2, Bool.false_eq_true, ite_false]
        exact self_run (c := c) hS
      · have hc : coverSpec lo hi x = (lo, hi) := by simp [coverSpec, hx1, hx2]
        rw [hc]
        exact ⟨rfl, rfl, rfl, ⟨fs, hf, hlo, hhi⟩, fun _ _ => rfl⟩

/-- ずらしても幅は変わらない。 -/
theorem shift_width (lo hi d : Int) : (hi + d) - (lo + d) = hi - lo := by omega

/-- ずらした区間に `y + d` が入ることと、元の区間に `y` が入ることは同じ。 -/
theorem shift_include (lo hi d y : Int) : (lo + d ≤ y + d ∧ y + d ≤ hi + d) ↔ (lo ≤ y ∧ y ≤ hi) := by omega

/-- `cover!(x)` で広げた区間は、`x` と元の区間をどちらも含む。 -/
theorem cover_contains (lo hi x : Int) (h : lo ≤ hi) :
    (coverSpec lo hi x).1 ≤ x ∧ x ≤ (coverSpec lo hi x).2 ∧
      (coverSpec lo hi x).1 ≤ lo ∧ hi ≤ (coverSpec lo hi x).2 := by
  unfold coverSpec; split
  · simp; omega
  · split <;> simp <;> omega

end SpinelSem.Specs.Interval
