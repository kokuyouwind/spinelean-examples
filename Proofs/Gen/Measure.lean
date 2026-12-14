-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/measure.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Measure

open SpinelSem

/-- `module Measure` の `def fits_in?(limit)` -/
def Measure.«fits_in?» : MethodDef where
  name := "fits_in?"
  params := ["limit"]
  body := (.binop .le (.send .self "size" []) (.var "limit"))

/-- `module Measure` の `def longer_than?(other)` -/
def Measure.«longer_than?» : MethodDef where
  name := "longer_than?"
  params := ["other"]
  body := (.binop .gt (.send .self "size" []) (.send (.var "other") "size" []))

/-- `module Measure` の `def scaled(n)` -/
def Measure.«scaled» : MethodDef where
  name := "scaled"
  params := ["n"]
  body := (.binop .mul (.send .self "size" []) (.var "n"))

/-- `module Measure` -/
def «Measure» : ClassDef where
  name := "Measure"
  members := [.defn Measure.«fits_in?», .defn Measure.«longer_than?», .defn Measure.«scaled»]
  isModule := true

/-- `class Segment` の `def initialize(lo, hi)` -/
def Segment.«initialize» : MethodDef where
  name := "initialize"
  params := ["lo", "hi"]
  body := (.seq (.ivarSet "@lo" (.var "lo")) (.ivarSet "@hi" (.var "hi")))

/-- `class Segment` の `def size()` -/
def Segment.«size» : MethodDef where
  name := "size"
  params := []
  body := (.binop .sub (.send .self "hi" []) (.send .self "lo" []))

/-- `class Segment` -/
def «Segment» : ClassDef where
  name := "Segment"
  members := [.reader "lo", .reader "hi", .defn Segment.«initialize», .defn Segment.«size»]
  includes := ["Measure"]

/-- `class Word` の `def initialize(text)` -/
def Word.«initialize» : MethodDef where
  name := "initialize"
  params := ["text"]
  body := (.ivarSet "@text" (.var "text"))

/-- `class Word` の `def size()` -/
def Word.«size» : MethodDef where
  name := "size"
  params := []
  body := (.send (.send .self "text" []) "length" [])

/-- `class Word` -/
def «Word» : ClassDef where
  name := "Word"
  members := [.reader "text", .defn Word.«initialize», .defn Word.«size»]
  includes := ["Measure"]

/-- `lib/measure.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Measure»,
  .classDef «Segment»,
  .classDef «Word»,
  .expr (.assign "s" (.new "Segment" [(.int 3), (.int 10)])),
  .expr (.assign "w" (.new "Word" [(.str "spinel")])),
  .expr (.puts [(.send (.var "s") "fits_in?" [(.int 7)])]),
  .expr (.puts [(.send (.var "s") "fits_in?" [(.int 6)])]),
  .expr (.puts [(.send (.var "w") "fits_in?" [(.int 5)])]),
  .expr (.puts [(.send (.var "s") "longer_than?" [(.var "w")])]),
  .expr (.puts [(.send (.var "w") "longer_than?" [(.var "s")])]),
  .expr (.puts [(.send (.var "s") "scaled" [(.int 3)])]),
  .expr (.puts [(.send (.var "w") "scaled" [(.int 2)])])]

end SpinelSem.FromRuby.Measure

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Measure.Code

open SpinelSem

/-- `module Measure` の `def fits_in?(limit)` を翻訳した Lean のコード。 -/
def Measure.«fits_in?» (call : Callee) : RubyM Value := do
  binop .le (← dispatch call (← selfVal) "size" []) (← var "limit")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Measure.«fits_in?_eq» (call : Callee) : denote call Measure.Measure.«fits_in?».body = Measure.«fits_in?» call := by
  simp only [Measure.Measure.«fits_in?», Measure.«fits_in?», denote_unfold] <;> rfl

/-- `module Measure` の `def longer_than?(other)` を翻訳した Lean のコード。 -/
def Measure.«longer_than?» (call : Callee) : RubyM Value := do
  binop .gt (← dispatch call (← selfVal) "size" []) (← dispatch call (← var "other") "size" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Measure.«longer_than?_eq» (call : Callee) : denote call Measure.Measure.«longer_than?».body = Measure.«longer_than?» call := by
  simp only [Measure.Measure.«longer_than?», Measure.«longer_than?», denote_unfold] <;> rfl

/-- `module Measure` の `def scaled(n)` を翻訳した Lean のコード。 -/
def Measure.«scaled» (call : Callee) : RubyM Value := do
  binop .mul (← dispatch call (← selfVal) "size" []) (← var "n")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Measure.«scaled_eq» (call : Callee) : denote call Measure.Measure.«scaled».body = Measure.«scaled» call := by
  simp only [Measure.Measure.«scaled», Measure.«scaled», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Segment` の `def initialize(lo, hi)` を翻訳した Lean のコード。 -/
def Segment.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@lo" (← var "lo")
  ivarSet "@hi" (← var "hi")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Segment.«initialize_eq» (call : Callee) : denote call Measure.Segment.«initialize».body = Segment.«initialize» call := by
  simp only [Measure.Segment.«initialize», Segment.«initialize», denote_unfold] <;> rfl

/-- `class Segment` の `def size()` を翻訳した Lean のコード。 -/
def Segment.«size» (call : Callee) : RubyM Value := do
  binop .sub (← dispatch call (← selfVal) "hi" []) (← dispatch call (← selfVal) "lo" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Segment.«size_eq» (call : Callee) : denote call Measure.Segment.«size».body = Segment.«size» call := by
  simp only [Measure.Segment.«size», Segment.«size», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Word` の `def initialize(text)` を翻訳した Lean のコード。 -/
def Word.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@text" (← var "text")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Word.«initialize_eq» (call : Callee) : denote call Measure.Word.«initialize».body = Word.«initialize» call := by
  simp only [Measure.Word.«initialize», Word.«initialize», denote_unfold] <;> rfl

/-- `class Word` の `def size()` を翻訳した Lean のコード。 -/
def Word.«size» (call : Callee) : RubyM Value := do
  dispatch call (← dispatch call (← selfVal) "text" []) "length" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Word.«size_eq» (call : Callee) : denote call Measure.Word.«size».body = Word.«size» call := by
  simp only [Measure.Word.«size», Word.«size», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Measure.Code
