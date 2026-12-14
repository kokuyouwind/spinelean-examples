-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/array_loops.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayLoops

open SpinelSem

/-- `def sum_of(a)` -/
def «sum_of» : MethodDef where
  name := "sum_of"
  params := ["a"]
  body := (.seq (.assign "s" (.int 0)) (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.var "a") "size" [])) (.seq (.assign "s" (.binop .add (.var "s") (.send (.var "a") "[]" [(.var "i")]))) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "s"))))

/-- `def max_of(a)` -/
def «max_of» : MethodDef where
  name := "max_of"
  params := ["a"]
  body := (.ite (.binop .eq (.send (.var "a") "size" []) (.int 0)) .nil (.seq (.assign "m" (.send (.var "a") "[]" [(.int 0)])) (.seq (.assign "i" (.int 1)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.var "a") "size" [])) (.seq (.ite (.binop .gt (.send (.var "a") "[]" [(.var "i")]) (.var "m")) (.assign "m" (.send (.var "a") "[]" [(.var "i")])) .nil) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "m")))))

/-- `def count_at_least(a, t)` -/
def «count_at_least» : MethodDef where
  name := "count_at_least"
  params := ["a", "t"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "a") "each" [] ["x"] ["x"] (.ite (.binop .ge (.var "x") (.var "t")) (.assign "n" (.binop .add (.var "n") (.int 1))) .nil)) (.var "n")))

/-- `lib/array_loops.rb` のプログラム全体。 -/
def program : Program := [
  .defn «sum_of»,
  .defn «max_of»,
  .defn «count_at_least»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5), (.int 9), (.int 2), (.int 6)])),
  .expr (.puts [(.call "sum_of" [(.var "xs")])]),
  .expr (.puts [(.call "max_of" [(.var "xs")])]),
  .expr (.puts [(.call "sum_of" [(.arr [])])]),
  .expr (.pOut [(.call "max_of" [(.arr [])])]),
  .expr (.puts [(.call "max_of" [(.arr [(.int (-7)), (.int (-2)), (.int (-5))])])]),
  .expr (.puts [(.call "count_at_least" [(.var "xs"), (.int 4)])]),
  .expr (.puts [(.call "count_at_least" [(.arr []), (.int 0)])])]

end SpinelSem.FromRuby.ArrayLoops

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayLoops.Code

open SpinelSem

/-- `def sum_of(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «sum_of» (call : Callee) : RubyM Value := do
  let _ ← assign "s" (← lit 0)
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← var "a") "size" [])) (do
    let _ ← assign "s" (← binop .add (← var "s") (← dispatch call (← var "a") "[]" [← var "i"]))
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "s"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «sum_of_eq» (call : Callee) : denote call ArrayLoops.«sum_of».body = «sum_of» call := by
  simp only [ArrayLoops.«sum_of», «sum_of», denote_unfold] <;> rfl

/-- `def max_of(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «max_of» (call : Callee) : RubyM Value := do
  if (← binop .eq (← dispatch call (← var "a") "size" []) (← lit 0)).truthy then
    pure .nil
  else
    let _ ← assign "m" (← dispatch call (← var "a") "[]" [← lit 0])
    let _ ← assign "i" (← lit 1)
    let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← var "a") "size" [])) (do
      let _ ← if (← binop .gt (← dispatch call (← var "a") "[]" [← var "i"]) (← var "m")).truthy then (do
          assign "m" (← dispatch call (← var "a") "[]" [← var "i"])
        ) else (do
          pure .nil
        )
      assign "i" (← binop .add (← var "i") (← lit 1))
    )
    var "m"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «max_of_eq» (call : Callee) : denote call ArrayLoops.«max_of».body = «max_of» call := by
  simp only [ArrayLoops.«max_of», «max_of», denote_unfold] <;> rfl

/-- `def count_at_least(a, t)` を翻訳した Lean のコード（引数はローカル変数 `a`, `t`）。 -/
def «count_at_least» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "a") "each" [] (blockM ["x"] ["x"] (do
    if (← binop .ge (← var "x") (← var "t")).truthy then
      assign "n" (← binop .add (← var "n") (← lit 1))
    else
      pure .nil
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_at_least_eq» (call : Callee) : denote call ArrayLoops.«count_at_least».body = «count_at_least» call := by
  simp only [ArrayLoops.«count_at_least», «count_at_least», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayLoops.Code
