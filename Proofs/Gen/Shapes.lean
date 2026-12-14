-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/shapes.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Shapes

open SpinelSem

/-- `class Rect` の `def initialize(w, h)` -/
def Rect.«initialize» : MethodDef where
  name := "initialize"
  params := ["w", "h"]
  body := (.seq (.ivarSet "@w" (.var "w")) (.ivarSet "@h" (.var "h")))

/-- `class Rect` の `def area()` -/
def Rect.«area» : MethodDef where
  name := "area"
  params := []
  body := (.binop .mul (.send .self "w" []) (.send .self "h" []))

/-- `class Rect` の `def perimeter()` -/
def Rect.«perimeter» : MethodDef where
  name := "perimeter"
  params := []
  body := (.binop .mul (.int 2) (.binop .add (.send .self "w" []) (.send .self "h" [])))

/-- `class Rect` -/
def «Rect» : ClassDef where
  name := "Rect"
  members := [.reader "w", .reader "h", .defn Rect.«initialize», .defn Rect.«area», .defn Rect.«perimeter»]

/-- `class Square` の `def initialize(s)` -/
def Square.«initialize» : MethodDef where
  name := "initialize"
  params := ["s"]
  body := (.assign "%ctor" (.call "Rect#initialize" [(.var "%ctor"), (.var "s"), (.var "s")]))

/-- `class Square < Rect` -/
def «Square» : ClassDef where
  name := "Square"
  members := [.defn Square.«initialize»]
  parent := some "Rect"

/-- `class Frame` の `def initialize(w, h, t)` -/
def Frame.«initialize» : MethodDef where
  name := "initialize"
  params := ["w", "h", "t"]
  body := (.seq (.assign "%ctor" (.call "Rect#initialize" [(.var "%ctor"), (.var "w"), (.var "h")])) (.ivarSet "@t" (.var "t")))

/-- `class Frame` の `def area()` -/
def Frame.«area» : MethodDef where
  name := "area"
  params := []
  body := (.binop .sub (.call "Rect#area" [.self]) (.binop .mul (.binop .sub (.send .self "w" []) (.binop .mul (.int 2) (.send .self "t" []))) (.binop .sub (.send .self "h" []) (.binop .mul (.int 2) (.send .self "t" [])))))

/-- `class Frame < Rect` -/
def «Frame» : ClassDef where
  name := "Frame"
  members := [.reader "t", .defn Frame.«initialize», .defn Frame.«area»]
  parent := some "Rect"

/-- `lib/shapes.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Rect»,
  .classDef «Square»,
  .classDef «Frame»,
  .expr (.puts [(.send (.new "Rect" [(.int 3), (.int 4)]) "area" [])]),
  .expr (.puts [(.send (.new "Square" [(.int 5)]) "area" [])]),
  .expr (.puts [(.send (.new "Square" [(.int 5)]) "perimeter" [])]),
  .expr (.puts [(.send (.new "Frame" [(.int 10), (.int 6), (.int 1)]) "area" [])]),
  .expr (.puts [(.send (.new "Frame" [(.int 10), (.int 6), (.int 1)]) "perimeter" [])]),
  .expr (.puts [(.isA (.new "Frame" [(.int 10), (.int 6), (.int 1)]) "Rect")])]

end SpinelSem.FromRuby.Shapes

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Shapes.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Rect` の `def initialize(w, h)` を翻訳した Lean のコード。 -/
def Rect.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@w" (← var "w")
  ivarSet "@h" (← var "h")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«initialize_eq» (call : Callee) : denote call Shapes.Rect.«initialize».body = Rect.«initialize» call := by
  simp only [Shapes.Rect.«initialize», Rect.«initialize», denote_unfold] <;> rfl

/-- `class Rect` の `def area()` を翻訳した Lean のコード。 -/
def Rect.«area» (call : Callee) : RubyM Value := do
  binop .mul (← dispatch call (← selfVal) "w" []) (← dispatch call (← selfVal) "h" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«area_eq» (call : Callee) : denote call Shapes.Rect.«area».body = Rect.«area» call := by
  simp only [Shapes.Rect.«area», Rect.«area», denote_unfold] <;> rfl

/-- `class Rect` の `def perimeter()` を翻訳した Lean のコード。 -/
def Rect.«perimeter» (call : Callee) : RubyM Value := do
  binop .mul (← lit 2) (← binop .add (← dispatch call (← selfVal) "w" []) (← dispatch call (← selfVal) "h" []))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Rect.«perimeter_eq» (call : Callee) : denote call Shapes.Rect.«perimeter».body = Rect.«perimeter» call := by
  simp only [Shapes.Rect.«perimeter», Rect.«perimeter», denote_unfold] <;> rfl

/-- `class Square` の `def initialize(s)` を翻訳した Lean のコード。 -/
def Square.«initialize» (call : Callee) : RubyM Value := do
  assign "%ctor" (← call "Rect#initialize" [← var "%ctor", ← var "s", ← var "s"])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Square.«initialize_eq» (call : Callee) : denote call Shapes.Square.«initialize».body = Square.«initialize» call := by
  simp only [Shapes.Square.«initialize», Square.«initialize», denote_unfold] <;> rfl

/-- `class Frame` の `def initialize(w, h, t)` を翻訳した Lean のコード。 -/
def Frame.«initialize» (call : Callee) : RubyM Value := do
  let _ ← assign "%ctor" (← call "Rect#initialize" [← var "%ctor", ← var "w", ← var "h"])
  ivarSet "@t" (← var "t")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Frame.«initialize_eq» (call : Callee) : denote call Shapes.Frame.«initialize».body = Frame.«initialize» call := by
  simp only [Shapes.Frame.«initialize», Frame.«initialize», denote_unfold] <;> rfl

/-- `class Frame` の `def area()` を翻訳した Lean のコード。 -/
def Frame.«area» (call : Callee) : RubyM Value := do
  binop .sub (← call "Rect#area" [← selfVal]) (← binop .mul (← binop .sub (← dispatch call (← selfVal) "w" []) (← binop .mul (← lit 2) (← dispatch call (← selfVal) "t" []))) (← binop .sub (← dispatch call (← selfVal) "h" []) (← binop .mul (← lit 2) (← dispatch call (← selfVal) "t" []))))

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Frame.«area_eq» (call : Callee) : denote call Shapes.Frame.«area».body = Frame.«area» call := by
  simp only [Shapes.Frame.«area», Frame.«area», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Shapes.Code
