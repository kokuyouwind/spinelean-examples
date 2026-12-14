-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/word_count.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.WordCount

open SpinelSem

/-- `def word_count(s)` -/
def «word_count» : MethodDef where
  name := "word_count"
  params := ["s"]
  body := (.seq (.assign "counts" (.hash [(.int 0)])) (.seq (.sendBlock (.send (.var "s") "split" []) "each" [] ["w"] ["w"] (.send (.var "counts") "[]=" [(.var "w"), (.binop .add (.send (.var "counts") "[]" [(.var "w")]) (.int 1))])) (.var "counts")))

/-- `def most_frequent(counts)` -/
def «most_frequent» : MethodDef where
  name := "most_frequent"
  params := ["counts"]
  body := (.seq (.assign "best" .nil) (.seq (.assign "best_n" (.int 0)) (.seq (.sendBlock (.var "counts") "each" [] ["w", "n"] ["w", "n"] (.ite (.binop .gt (.var "n") (.var "best_n")) (.seq (.assign "best" (.var "w")) (.assign "best_n" (.var "n"))) .nil)) (.var "best"))))

/-- `lib/word_count.rb` のプログラム全体。 -/
def program : Program := [
  .defn «word_count»,
  .defn «most_frequent»,
  .expr (.assign "c" (.call "word_count" [(.str "the cat and the hat and the bat")])),
  .expr (.pOut [(.var "c")]),
  .expr (.puts [(.send (.var "c") "[]" [(.str "the")])]),
  .expr (.puts [(.send (.var "c") "[]" [(.str "dog")])]),
  .expr (.puts [(.call "most_frequent" [(.var "c")])]),
  .expr (.pOut [(.call "word_count" [(.str "")])]),
  .expr (.pOut [(.call "most_frequent" [(.call "word_count" [(.str "  ")])])])]

end SpinelSem.FromRuby.WordCount

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.WordCount.Code

open SpinelSem

/-- `def word_count(s)` を翻訳した Lean のコード（引数はローカル変数 `s`）。 -/
def «word_count» (call : Callee) : RubyM Value := do
  let _ ← assign "counts" (← hashLit [← lit 0])
  let _ ← sendBlock call (← dispatch call (← var "s") "split" []) "each" [] (blockM ["w"] ["w"] (do
    dispatch call (← var "counts") "[]=" [← var "w", ← binop .add (← dispatch call (← var "counts") "[]" [← var "w"]) (← lit 1)]
  ))
  var "counts"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «word_count_eq» (call : Callee) : denote call WordCount.«word_count».body = «word_count» call := by
  simp only [WordCount.«word_count», «word_count», denote_unfold] <;> rfl

/-- `def most_frequent(counts)` を翻訳した Lean のコード（引数はローカル変数 `counts`）。 -/
def «most_frequent» (call : Callee) : RubyM Value := do
  let _ ← assign "best" .nil
  let _ ← assign "best_n" (← lit 0)
  let _ ← sendBlock call (← var "counts") "each" [] (blockM ["w", "n"] ["w", "n"] (do
    if (← binop .gt (← var "n") (← var "best_n")).truthy then
      let _ ← assign "best" (← var "w")
      assign "best_n" (← var "n")
    else
      pure .nil
  ))
  var "best"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «most_frequent_eq» (call : Callee) : denote call WordCount.«most_frequent».body = «most_frequent» call := by
  simp only [WordCount.«most_frequent», «most_frequent», denote_unfold] <;> rfl

end SpinelSem.FromRuby.WordCount.Code
