import SpinelSem.SpecSupport
import Proofs.Gen.Clamp

/-!
# lib/clamp.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Clamp.Code.<メソッド名>`）と、
それが評価器と一致すること（`Clamp.Code.<メソッド名>_eq`）は `Proofs/Gen/Clamp.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Clamp

open SpinelSem SpinelSem.FromRuby

/-- **lib/clamp.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Clamp.program =
      { stdout := "5\n0\n10\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- メソッド表（`clamp` だけを定義したもの）。 -/
abbrev methods : Methods := [Clamp.«clamp»]

/-- `clamp(x, lo, hi)` の仕様（Lean で書いたもの）: x が lo より小さければ lo、hi より大きければ hi、そうでなければ x。 -/
def clampSpec (x lo hi : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/-- **`clamp(x, lo, hi)` の仕様**: 状態を変えずに `clampSpec x lo hi` を返す（CRuby モードでも Spinel モードでも。
比べるだけで計算をしないので、整数の範囲の前提はいらない）。 -/
theorem clamp_call (x lo hi : Int) (k : Nat) (c : Ctx) (st : St) :
    table methods (k + 1) "clamp" [.int x, .int lo, .int hi] c st = (.ok (.int (clampSpec x lo hi)), st) := by
  refine table_call_pure { st with env := [("x", .int x), ("lo", .int lo), ("hi", .int hi)] }
    (m := Clamp.«clamp») rfl rfl ?_ rfl
  rw [Clamp.Code.«clamp_eq»]
  have hp : Clamp.«clamp».params = ["x", "lo", "hi"] := rfl
  by_cases h1 : x < lo <;> by_cases h2 : hi < x <;>
  simp [Clamp.Code.«clamp», hp, h1, h2, clampSpec, RubyM.bind_run, var_run, Env.lookup, List.zip, List.zipWith,
    List.lookup, bindO_ok, binop_int, evalBinOp_lt, evalBinOp_gt, liftE_ok, truthy_bool]

/-- **性質**: lo ≤ hi なら、`clamp(x, lo, hi)` は lo 以上 hi 以下の整数を返す。 -/
theorem clamp_in_range (x lo hi : Int) (h : lo ≤ hi) (k : Nat) (c : Ctx) (st : St) :
    ∃ r, table methods (k + 1) "clamp" [.int x, .int lo, .int hi] c st = (.ok (.int r), st) ∧ lo ≤ r ∧ r ≤ hi := by
  refine ⟨clampSpec x lo hi, clamp_call x lo hi k c st, ?_⟩
  unfold clampSpec
  by_cases h1 : x < lo <;> by_cases h2 : hi < x <;> simp [h1, h2] <;> omega

end SpinelSem.Specs.Clamp
