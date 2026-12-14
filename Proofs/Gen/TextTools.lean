-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/text_tools.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.TextTools

open SpinelSem

/-- `def palindrome?(s)` -/
def «palindrome?» : MethodDef where
  name := "palindrome?"
  params := ["s"]
  body := (.seq (.assign "t" (.send (.var "s") "downcase" [])) (.binop .eq (.var "t") (.send (.var "t") "reverse" [])))

/-- `def count_vowels(s)` -/
def «count_vowels» : MethodDef where
  name := "count_vowels"
  params := ["s"]
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.var "s") "each_char" [] ["ch"] ["ch"] (.ite (.send (.str "aeiou") "include?" [(.var "ch")]) (.assign "n" (.binop .add (.var "n") (.int 1))) .nil)) (.var "n")))

/-- `def initials(s)` -/
def «initials» : MethodDef where
  name := "initials"
  params := ["s"]
  body := (.seq (.assign "r" (.str "")) (.seq (.sendBlock (.send (.var "s") "split" []) "each" [] ["w"] ["w"] (.assign "r" (.binop .add (.var "r") (.send (.send (.var "w") "[]" [(.int 0)]) "upcase" [])))) (.var "r")))

/-- `lib/text_tools.rb` のプログラム全体。 -/
def program : Program := [
  .defn «palindrome?»,
  .defn «count_vowels»,
  .defn «initials»,
  .expr (.pOut [(.call "palindrome?" [(.str "Level")])]),
  .expr (.pOut [(.call "palindrome?" [(.str "spinel")])]),
  .expr (.pOut [(.call "palindrome?" [(.str "")])]),
  .expr (.puts [(.call "count_vowels" [(.str "programming in ruby")])]),
  .expr (.puts [(.call "count_vowels" [(.str "")])]),
  .expr (.puts [(.call "initials" [(.str "ruby kaigi miyazaki")])]),
  .expr (.pOut [(.call "initials" [(.str "")])])]

end SpinelSem.FromRuby.TextTools

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.TextTools.Code

open SpinelSem

/-- `def palindrome?(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «palindrome?» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← dispatch call (← var "s") "downcase" [])
  binop .eq (← var "t") (← dispatch call (← var "t") "reverse" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «palindrome?_eq» (call : Callee) : denote call TextTools.«palindrome?».body = «palindrome?» call := by
  simp only [TextTools.«palindrome?», «palindrome?», denote_unfold] <;> rfl

/-- `def count_vowels(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «count_vowels» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← var "s") "each_char" [] (blockM ["ch"] ["ch"] (do
    if (← dispatch call (← strLit "aeiou") "include?" [← var "ch"]).truthy then
      assign "n" (← binop .add (← var "n") (← lit 1))
    else
      pure .nil
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «count_vowels_eq» (call : Callee) : denote call TextTools.«count_vowels».body = «count_vowels» call := by
  simp only [TextTools.«count_vowels», «count_vowels», denote_unfold] <;> rfl

/-- `def initials(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «initials» (call : Callee) : RubyM Value := do
  let _ ← assign "r" (← strLit "")
  let _ ← sendBlock call (← dispatch call (← var "s") "split" []) "each" [] (blockM ["w"] ["w"] (do
    assign "r" (← binop .add (← var "r") (← dispatch call (← dispatch call (← var "w") "[]" [← lit 0]) "upcase" []))
  ))
  var "r"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «initials_eq» (call : Callee) : denote call TextTools.«initials».body = «initials» call := by
  simp only [TextTools.«initials», «initials», denote_unfold] <;> rfl

end SpinelSem.FromRuby.TextTools.Code
