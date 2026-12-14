-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/array_mutate.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.ArrayMutate

open SpinelSem

/-- `def double_all(a)` -/
def «double_all» : MethodDef where
  name := "double_all"
  params := ["a"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.var "a") "size" [])) (.seq (.send (.var "a") "[]=" [(.var "i"), (.binop .mul (.send (.var "a") "[]" [(.var "i")]) (.int 2))]) (.assign "i" (.binop .add (.var "i") (.int 1))))) (.var "a")))

/-- `def swap(a, i, j)` -/
def «swap» : MethodDef where
  name := "swap"
  params := ["a", "i", "j"]
  body := (.seq (.assign "t" (.send (.var "a") "[]" [(.var "i")])) (.seq (.send (.var "a") "[]=" [(.var "i"), (.send (.var "a") "[]" [(.var "j")])]) (.seq (.send (.var "a") "[]=" [(.var "j"), (.var "t")]) .nil)))

/-- `def reverse_in_place(a)` -/
def «reverse_in_place» : MethodDef where
  name := "reverse_in_place"
  params := ["a"]
  body := (.seq (.assign "i" (.int 0)) (.seq (.assign "j" (.binop .sub (.send (.var "a") "size" []) (.int 1))) (.seq (.whileLoop (.binop .lt (.var "i") (.var "j")) (.seq (.call "swap" [(.var "a"), (.var "i"), (.var "j")]) (.seq (.assign "i" (.binop .add (.var "i") (.int 1))) (.assign "j" (.binop .sub (.var "j") (.int 1)))))) (.var "a"))))

/-- `def insertion_sort(a)` -/
def «insertion_sort» : MethodDef where
  name := "insertion_sort"
  params := ["a"]
  body := (.seq (.assign "i" (.int 1)) (.seq (.whileLoop (.binop .lt (.var "i") (.send (.var "a") "size" [])) (.seq (.assign "v" (.send (.var "a") "[]" [(.var "i")])) (.seq (.assign "j" (.var "i")) (.seq (.whileLoop (.andOp (.binop .gt (.var "j") (.int 0)) (.binop .gt (.send (.var "a") "[]" [(.binop .sub (.var "j") (.int 1))]) (.var "v"))) (.seq (.send (.var "a") "[]=" [(.var "j"), (.send (.var "a") "[]" [(.binop .sub (.var "j") (.int 1))])]) (.assign "j" (.binop .sub (.var "j") (.int 1))))) (.seq (.send (.var "a") "[]=" [(.var "j"), (.var "v")]) (.assign "i" (.binop .add (.var "i") (.int 1)))))))) (.var "a")))

/-- `lib/array_mutate.rb` のプログラム全体。 -/
def program : Program := [
  .defn «double_all»,
  .defn «swap»,
  .defn «reverse_in_place»,
  .defn «insertion_sort»,
  .expr (.assign "xs" (.arr [(.int 3), (.int 1), (.int 4), (.int 1), (.int 5)])),
  .expr (.call "double_all" [(.var "xs")]),
  .expr (.pOut [(.var "xs")]),
  .expr (.call "reverse_in_place" [(.var "xs")]),
  .expr (.pOut [(.var "xs")]),
  .expr (.assign "ys" (.arr [(.int 5), (.int 2), (.int 9), (.int 1), (.int 5), (.int 6), (.int 2)])),
  .expr (.call "insertion_sort" [(.var "ys")]),
  .expr (.pOut [(.var "ys")]),
  .expr (.pOut [(.call "reverse_in_place" [(.arr [])])]),
  .expr (.pOut [(.call "reverse_in_place" [(.arr [(.int 8)])])]),
  .expr (.pOut [(.call "insertion_sort" [(.arr [])])]),
  .expr (.pOut [(.call "insertion_sort" [(.arr [(.int 3), (.int 2), (.int 1)])])])]

end SpinelSem.FromRuby.ArrayMutate

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.ArrayMutate.Code

open SpinelSem

/-- `def double_all(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «double_all» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← var "a") "size" [])) (do
    let _ ← dispatch call (← var "a") "[]=" [← var "i", ← binop .mul (← dispatch call (← var "a") "[]" [← var "i"]) (← lit 2)]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «double_all_eq» (call : Callee) : denote call ArrayMutate.«double_all».body = «double_all» call := by
  simp only [ArrayMutate.«double_all», «double_all», denote_unfold] <;> rfl

/-- `def swap(a, i, j)` を翻訳した Lean のコード（引数はローカル変数 `a`, `i`, `j`）。 -/
def «swap» (call : Callee) : RubyM Value := do
  let _ ← assign "t" (← dispatch call (← var "a") "[]" [← var "i"])
  let _ ← dispatch call (← var "a") "[]=" [← var "i", ← dispatch call (← var "a") "[]" [← var "j"]]
  let _ ← dispatch call (← var "a") "[]=" [← var "j", ← var "t"]
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «swap_eq» (call : Callee) : denote call ArrayMutate.«swap».body = «swap» call := by
  simp only [ArrayMutate.«swap», «swap», denote_unfold] <;> rfl

/-- `def reverse_in_place(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «reverse_in_place» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 0)
  let _ ← assign "j" (← binop .sub (← dispatch call (← var "a") "size" []) (← lit 1))
  let _ ← whileM (do binop .lt (← var "i") (← var "j")) (do
    let _ ← call "swap" [← var "a", ← var "i", ← var "j"]
    let _ ← assign "i" (← binop .add (← var "i") (← lit 1))
    assign "j" (← binop .sub (← var "j") (← lit 1))
  )
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «reverse_in_place_eq» (call : Callee) : denote call ArrayMutate.«reverse_in_place».body = «reverse_in_place» call := by
  simp only [ArrayMutate.«reverse_in_place», «reverse_in_place», denote_unfold] <;> rfl

/-- `def insertion_sort(a)` を翻訳した Lean のコード（引数はローカル変数 `a`）。 -/
def «insertion_sort» (call : Callee) : RubyM Value := do
  let _ ← assign "i" (← lit 1)
  let _ ← whileM (do binop .lt (← var "i") (← dispatch call (← var "a") "size" [])) (do
    let _ ← assign "v" (← dispatch call (← var "a") "[]" [← var "i"])
    let _ ← assign "j" (← var "i")
    let _ ← whileM (do andM (do binop .gt (← var "j") (← lit 0)) (do binop .gt (← dispatch call (← var "a") "[]" [← binop .sub (← var "j") (← lit 1)]) (← var "v"))) (do
      let _ ← dispatch call (← var "a") "[]=" [← var "j", ← dispatch call (← var "a") "[]" [← binop .sub (← var "j") (← lit 1)]]
      assign "j" (← binop .sub (← var "j") (← lit 1))
    )
    let _ ← dispatch call (← var "a") "[]=" [← var "j", ← var "v"]
    assign "i" (← binop .add (← var "i") (← lit 1))
  )
  var "a"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «insertion_sort_eq» (call : Callee) : denote call ArrayMutate.«insertion_sort».body = «insertion_sort» call := by
  simp only [ArrayMutate.«insertion_sort», «insertion_sort», denote_unfold] <;> rfl

end SpinelSem.FromRuby.ArrayMutate.Code
