-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/cart.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Cart

open SpinelSem

/-- `class Item` の `def initialize(price, qty)` -/
def Item.«initialize» : MethodDef where
  name := "initialize"
  params := ["price", "qty"]
  body := (.seq (.ivarSet "@price" (.var "price")) (.ivarSet "@qty" (.var "qty")))

/-- `class Item` の `def subtotal()` -/
def Item.«subtotal» : MethodDef where
  name := "subtotal"
  params := []
  body := (.binop .mul (.send .self "price" []) (.send .self "qty" []))

/-- `class Item` -/
def «Item» : ClassDef where
  name := "Item"
  members := [.reader "price", .reader "qty", .defn Item.«initialize», .defn Item.«subtotal»]

/-- `class Cart` の `def initialize()` -/
def Cart.«initialize» : MethodDef where
  name := "initialize"
  params := []
  body := (.ivarSet "@items" (.arr []))

/-- `class Cart` の `def add(item)` -/
def Cart.«add» : MethodDef where
  name := "add"
  params := ["item"]
  body := (.seq (.send (.ivar "@items") "push" [(.var "item")]) (.send (.ivar "@items") "length" []))

/-- `class Cart` の `def total()` -/
def Cart.«total» : MethodDef where
  name := "total"
  params := []
  body := (.seq (.assign "sum" (.int 0)) (.seq (.sendBlock (.ivar "@items") "each" [] ["item"] ["item"] (.assign "sum" (.binop .add (.var "sum") (.send (.var "item") "subtotal" [])))) (.var "sum")))

/-- `class Cart` の `def count()` -/
def Cart.«count» : MethodDef where
  name := "count"
  params := []
  body := (.seq (.assign "n" (.int 0)) (.seq (.sendBlock (.ivar "@items") "each" [] ["item"] ["item"] (.assign "n" (.binop .add (.var "n") (.send (.var "item") "qty" [])))) (.var "n")))

/-- `class Cart` -/
def «Cart» : ClassDef where
  name := "Cart"
  members := [.defn Cart.«initialize», .defn Cart.«add», .defn Cart.«total», .defn Cart.«count»]

/-- `lib/cart.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Item»,
  .classDef «Cart»,
  .expr (.assign "cart" (.new "Cart" [])),
  .expr (.puts [(.send (.var "cart") "add" [(.new "Item" [(.int 120), (.int 3)])])]),
  .expr (.puts [(.send (.var "cart") "add" [(.new "Item" [(.int 80), (.int 1)])])]),
  .expr (.puts [(.send (.var "cart") "add" [(.new "Item" [(.int 500), (.int 2)])])]),
  .expr (.puts [(.send (.var "cart") "total" [])]),
  .expr (.puts [(.send (.var "cart") "count" [])])]

end SpinelSem.FromRuby.Cart

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Cart.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Item` の `def initialize(price, qty)` を翻訳した Lean のコード。 -/
def Item.«initialize» (call : Callee) : RubyM Value := do
  let _ ← ivarSet "@price" (← var "price")
  ivarSet "@qty" (← var "qty")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Item.«initialize_eq» (call : Callee) : denote call Cart.Item.«initialize».body = Item.«initialize» call := by
  simp only [Cart.Item.«initialize», Item.«initialize», denote_unfold] <;> rfl

/-- `class Item` の `def subtotal()` を翻訳した Lean のコード。 -/
def Item.«subtotal» (call : Callee) : RubyM Value := do
  binop .mul (← dispatch call (← selfVal) "price" []) (← dispatch call (← selfVal) "qty" [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Item.«subtotal_eq» (call : Callee) : denote call Cart.Item.«subtotal».body = Item.«subtotal» call := by
  simp only [Cart.Item.«subtotal», Item.«subtotal», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Cart` の `def initialize()` を翻訳した Lean のコード。 -/
def Cart.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@items" (← arrLit [])

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Cart.«initialize_eq» (call : Callee) : denote call Cart.Cart.«initialize».body = Cart.«initialize» call := by
  simp only [Cart.Cart.«initialize», Cart.«initialize», denote_unfold] <;> rfl

/-- `class Cart` の `def add(item)` を翻訳した Lean のコード。 -/
def Cart.«add» (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← ivar "@items") "push" [← var "item"]
  dispatch call (← ivar "@items") "length" []

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Cart.«add_eq» (call : Callee) : denote call Cart.Cart.«add».body = Cart.«add» call := by
  simp only [Cart.Cart.«add», Cart.«add», denote_unfold] <;> rfl

/-- `class Cart` の `def total()` を翻訳した Lean のコード。 -/
def Cart.«total» (call : Callee) : RubyM Value := do
  let _ ← assign "sum" (← lit 0)
  let _ ← sendBlock call (← ivar "@items") "each" [] (blockM ["item"] ["item"] (do
    assign "sum" (← binop .add (← var "sum") (← dispatch call (← var "item") "subtotal" []))
  ))
  var "sum"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Cart.«total_eq» (call : Callee) : denote call Cart.Cart.«total».body = Cart.«total» call := by
  simp only [Cart.Cart.«total», Cart.«total», denote_unfold] <;> rfl

/-- `class Cart` の `def count()` を翻訳した Lean のコード。 -/
def Cart.«count» (call : Callee) : RubyM Value := do
  let _ ← assign "n" (← lit 0)
  let _ ← sendBlock call (← ivar "@items") "each" [] (blockM ["item"] ["item"] (do
    assign "n" (← binop .add (← var "n") (← dispatch call (← var "item") "qty" []))
  ))
  var "n"

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Cart.«count_eq» (call : Callee) : denote call Cart.Cart.«count».body = Cart.«count» call := by
  simp only [Cart.Cart.«count», Cart.«count», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Cart.Code
