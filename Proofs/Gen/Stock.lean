-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/stock.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Stock

open SpinelSem

/-- `class Stock` の `def initialize(qty)` -/
def Stock.«initialize» : MethodDef where
  name := "initialize"
  params := ["qty"]
  body := (.ivarSet "@qty" (.var "qty"))

/-- `class Stock` -/
def «Stock» : ClassDef where
  name := "Stock"
  members := [.reader "qty", .writer "qty", .defn Stock.«initialize»]

/-- `class Product` の `def initialize(price, qty)` -/
def Product.«initialize» : MethodDef where
  name := "initialize"
  params := ["price", "qty"]
  body := (.seq (.assign "%ctor" (.call "Stock#initialize" [(.var "%ctor"), (.var "qty")])) (.ivarSet "@price" (.var "price")))

/-- `class Product` の `def value()` -/
def Product.«value» : MethodDef where
  name := "value"
  params := []
  body := (.binop .mul (.send .self "price" []) (.send .self "qty" []))

/-- `class Product < Stock` -/
def «Product» : ClassDef where
  name := "Product"
  members := [.reader "price", .defn Product.«initialize», .defn Product.«value»]
  parent := some "Stock"

/-- `class Shelf` の `def initialize()` -/
def Shelf.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.ivarSet "@items" (.arr []))

/-- `class Shelf` の `def add(item)` -/
def Shelf.«add» : MethodDef where
  name := "add"
  params := ["item"]
  body := (.seq (.send (.ivar "@items") "push" [(.var "item")]) (.send (.ivar "@items") "length" []))

/-- `class Shelf` の `def restock(n)` -/
def Shelf.«restock» : MethodDef where
  name := "restock"
  params := ["n"]
  body := (.seq (.sendBlock (.ivar "@items") "each" [] ["item"] ["item"] (.send (.var "item") "qty=" [(.binop .add (.send (.var "item") "qty" []) (.var "n"))])) .nil)

/-- `class Shelf` の `def total()` -/
def Shelf.«total» : MethodDef where
  name := "total"
  params := []
  body := (.seq (.assign "sum" (.int 0)) (.seq (.sendBlock (.ivar "@items") "each" [] ["item"] ["item"] (.assign "sum" (.binop .add (.var "sum") (.send (.var "item") "value" [])))) (.var "sum")))

/-- `class Shelf` -/
def «Shelf» : ClassDef where
  name := "Shelf"
  members := [.defn Shelf.«initialize», .defn Shelf.«add», .defn Shelf.«restock», .defn Shelf.«total»]

/-- `lib/stock.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Stock»,
  .classDef «Product»,
  .classDef «Shelf»,
  .expr (.assign "pen" (.new "Product" [(.int 120), (.int 3)])),
  .expr (.assign "ink" (.new "Product" [(.int 80), (.int 0)])),
  .expr (.assign "shelf" (.new "Shelf" [])),
  .expr (.puts [(.send (.var "shelf") "add" [(.var "pen")])]),
  .expr (.puts [(.send (.var "shelf") "add" [(.var "ink")])]),
  .expr (.puts [(.send (.var "shelf") "total" [])]),
  .expr (.send (.var "shelf") "restock" [(.int 2)]),
  .expr (.puts [(.send (.var "pen") "qty" [])]),
  .expr (.puts [(.send (.var "ink") "qty" [])]),
  .expr (.puts [(.send (.var "shelf") "total" [])]),
  .expr (.send (.var "pen") "qty=" [(.int 1)]),
  .expr (.puts [(.send (.var "shelf") "total" [])])]

end SpinelSem.FromRuby.Stock

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Stock.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Stock` の `def initialize(qty)` を翻訳した Lean のコード。 -/
def Stock.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@qty" (← var "qty")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Stock.«initialize_eq» (call : Callee) : denote call Stock.Stock.«initialize».body = Stock.«initialize» call := by
  simp only [Stock.Stock.«initialize», Stock.«initialize», denote_unfold] <;> rfl

/-- `class Product` の `def initialize(price, qty)` を翻訳した Lean のコード。 -/
def Product.«initialize» (call : Callee) : RubyM Value := do
  let _ ← assign "%ctor" (← call "Stock#initialize" [← var "%ctor", ← var "qty"])
  ivarSet "@price" (← var "price")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Product.«initialize_eq» (call : Callee) : denote call Stock.Product.«initialize».body = Product.«initialize» call := by
  simp only [Stock.Product.«initialize», Product.«initialize», denote_unfold] <;> rfl

/-- `class Product` の `def value()` を翻訳した Lean のコード。 -/
def Product.«value» (call : Callee) : RubyM Value := do
  binop .mul (← dispatch call (← selfVal) "price" []) (← dispatch call (← selfVal) "qty" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Product.«value_eq» (call : Callee) : denote call Stock.Product.«value».body = Product.«value» call := by
  simp only [Stock.Product.«value», Product.«value», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Shelf` の `def initialize()` を翻訳した Lean のコード。 -/
def Shelf.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@items" (← arrLit [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shelf.«initialize_eq» (call : Callee) : denote call Stock.Shelf.«initialize».body = Shelf.«initialize» call := by
  simp only [Stock.Shelf.«initialize», Shelf.«initialize», denote_unfold] <;> rfl

/-- `class Shelf` の `def add(item)` を翻訳した Lean のコード。 -/
def Shelf.«add» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← ivar "@items") "push" [← var "item"]
  dispatch call (← ivar "@items") "length" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shelf.«add_eq» (call : Callee) : denote call Stock.Shelf.«add».body = Shelf.«add» call := by
  simp only [Stock.Shelf.«add», Shelf.«add», denote_unfold] <;> rfl

/-- `class Shelf` の `def restock(n)` を翻訳した Lean のコード。 -/
def Shelf.«restock» (call : Callee) : RubyM Value := do
  let _ ← sendBlock call (← ivar "@items") "each" [] (blockM ["item"] ["item"] (do
    dispatch call (← var "item") "qty=" [← binop .add (← dispatch call (← var "item") "qty" []) (← var "n")]
  ))
  pure .nil

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shelf.«restock_eq» (call : Callee) : denote call Stock.Shelf.«restock».body = Shelf.«restock» call := by
  simp only [Stock.Shelf.«restock», Shelf.«restock», denote_unfold] <;> rfl

/-- `class Shelf` の `def total()` を翻訳した Lean のコード。 -/
def Shelf.«total» (call : Callee) : RubyM Value := do
  let _ ← assign "sum" (← lit 0)
  let _ ← sendBlock call (← ivar "@items") "each" [] (blockM ["item"] ["item"] (do
    assign "sum" (← binop .add (← var "sum") (← dispatch call (← var "item") "value" []))
  ))
  var "sum"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Shelf.«total_eq» (call : Callee) : denote call Stock.Shelf.«total».body = Shelf.«total» call := by
  simp only [Stock.Shelf.«total», Shelf.«total», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Stock.Code
