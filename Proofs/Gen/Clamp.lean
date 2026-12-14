-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/clamp.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Clamp

open SpinelSem

/-- `def clamp(x, lo, hi)` -/
def «clamp» : MethodDef where
  name := "clamp"
  params := ["x", "lo", "hi"]
  body := (.ite (.binop .lt (.var "x") (.var "lo")) (.var "lo") (.ite (.binop .gt (.var "x") (.var "hi")) (.var "hi") (.var "x")))

/-- `lib/clamp.rb` のプログラム全体。 -/
def program : Program := [
  .defn «clamp»,
  .expr (.puts [(.call "clamp" [(.int 5), (.int 0), (.int 10)])]),
  .expr (.puts [(.call "clamp" [(.int (-3)), (.int 0), (.int 10)])]),
  .expr (.puts [(.call "clamp" [(.int 42), (.int 0), (.int 10)])])]

end SpinelSem.FromRuby.Clamp

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Clamp.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `def clamp(x, lo, hi)` を翻訳した Lean のコード（引数はローカル変数 `x`, `lo`, `hi`）。 -/
def «clamp» (call : Callee) : RubyM Value := do
  if (← binop .lt (← var "x") (← var "lo")).truthy then
    var "lo"
  else
    if (← binop .gt (← var "x") (← var "hi")).truthy then
      var "hi"
    else
      var "x"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «clamp_eq» (call : Callee) : denote call Clamp.«clamp».body = «clamp» call := by
  simp only [Clamp.«clamp», «clamp», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Clamp.Code
