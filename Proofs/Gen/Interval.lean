-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/interval.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Interval

open SpinelSem

/-- `class Interval` の `def include?(x)` -/
def Interval.«include?» : MethodDef where
  name := "include?"
  params := ["x"]
  body := (.andOp (.binop .le (.send .self "lo" []) (.var "x")) (.binop .le (.var "x") (.send .self "hi" [])))

/-- `class Interval` の `def width()` -/
def Interval.«width» : MethodDef where
  name := "width"
  params := []
  body := (.binop .sub (.send .self "hi" []) (.send .self "lo" []))

/-- `class Interval` の `def shift!(d)` -/
def Interval.«shift!» : MethodDef where
  name := "shift!"
  params := ["d"]
  body := (.seq (.send .self "lo=" [(.binop .add (.send .self "lo" []) (.var "d"))]) (.seq (.send .self "hi=" [(.binop .add (.send .self "hi" []) (.var "d"))]) .self))

/-- `class Interval` の `def cover!(x)` -/
def Interval.«cover!» : MethodDef where
  name := "cover!"
  params := ["x"]
  body := (.seq (.ite (.binop .lt (.var "x") (.send .self "lo" [])) (.send .self "lo=" [(.var "x")]) (.ite (.binop .gt (.var "x") (.send .self "hi" [])) (.send .self "hi=" [(.var "x")]) .nil)) .self)

/-- `Interval = Struct.new(:lo, :hi)` -/
def «Interval» : ClassDef where
  name := "Interval"
  members := [.defn Interval.«include?», .defn Interval.«width», .defn Interval.«shift!», .defn Interval.«cover!»]
  struct := some ["lo", "hi"]

/-- `lib/interval.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Interval»,
  .expr (.assign "r" (.new "Interval" [(.int 3), (.int 7)])),
  .expr (.puts [(.send (.var "r") "include?" [(.int 5)])]),
  .expr (.puts [(.send (.var "r") "include?" [(.int 8)])]),
  .expr (.puts [(.send (.var "r") "width" [])]),
  .expr (.send (.var "r") "shift!" [(.int 10)]),
  .expr (.pOut [(.var "r")]),
  .expr (.puts [(.send (.var "r") "include?" [(.int 15)])]),
  .expr (.send (.var "r") "cover!" [(.int 2)]),
  .expr (.send (.var "r") "cover!" [(.int 30)]),
  .expr (.send (.var "r") "cover!" [(.int 20)]),
  .expr (.pOut [(.var "r")]),
  .expr (.puts [(.send (.var "r") "width" [])])]

end SpinelSem.FromRuby.Interval

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Interval.Code

open SpinelSem

/-- `class Interval` の `def include?(x)` を翻訳した Lean のコード。 -/
def Interval.«include?» (call : Callee) : RubyM Value := do
  andM (do binop .le (← dispatch call (← selfVal) "lo" []) (← var "x")) (do binop .le (← var "x") (← dispatch call (← selfVal) "hi" []))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Interval.«include?_eq» (call : Callee) : denote call Interval.Interval.«include?».body = Interval.«include?» call := by
  simp only [Interval.Interval.«include?», Interval.«include?», denote_unfold] <;> rfl

/-- `class Interval` の `def width()` を翻訳した Lean のコード。 -/
def Interval.«width» (call : Callee) : RubyM Value := do
  binop .sub (← dispatch call (← selfVal) "hi" []) (← dispatch call (← selfVal) "lo" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Interval.«width_eq» (call : Callee) : denote call Interval.Interval.«width».body = Interval.«width» call := by
  simp only [Interval.Interval.«width», Interval.«width», denote_unfold] <;> rfl

/-- `class Interval` の `def shift!(d)` を翻訳した Lean のコード。 -/
def Interval.«shift!» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← selfVal) "lo=" [← binop .add (← dispatch call (← selfVal) "lo" []) (← var "d")]
  let _ ← dispatch call (← selfVal) "hi=" [← binop .add (← dispatch call (← selfVal) "hi" []) (← var "d")]
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Interval.«shift!_eq» (call : Callee) : denote call Interval.Interval.«shift!».body = Interval.«shift!» call := by
  simp only [Interval.Interval.«shift!», Interval.«shift!», denote_unfold] <;> rfl

/-- `class Interval` の `def cover!(x)` を翻訳した Lean のコード。 -/
def Interval.«cover!» (call : Callee) : RubyM Value := do
  let _ ← if (← binop .lt (← var "x") (← dispatch call (← selfVal) "lo" [])).truthy then (do
      dispatch call (← selfVal) "lo=" [← var "x"]
    ) else (do
      if (← binop .gt (← var "x") (← dispatch call (← selfVal) "hi" [])).truthy then
        dispatch call (← selfVal) "hi=" [← var "x"]
      else
        pure .nil
    )
  selfVal

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Interval.«cover!_eq» (call : Callee) : denote call Interval.Interval.«cover!».body = Interval.«cover!» call := by
  simp only [Interval.Interval.«cover!», Interval.«cover!», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Interval.Code
