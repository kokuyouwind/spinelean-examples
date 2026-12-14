-- このファイルは生成物。手で編集しない（再生成: bin/spinelean gen）。
-- 生成元: lib/account.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.Account

open SpinelSem

/-- `class Account` の `def initialize(balance)` -/
def Account.«initialize» : MethodDef where
  name := "initialize"
  params := ["balance"]
  body := (.ivarSet "@balance" (.var "balance"))

/-- `class Account` の `def deposit(n)` -/
def Account.«deposit» : MethodDef where
  name := "deposit"
  params := ["n"]
  body := (.ite (.binop .gt (.var "n") (.int 0)) (.seq (.ivarSet "@balance" (.binop .add (.ivar "@balance") (.var "n"))) (.bool true)) (.bool false))

/-- `class Account` の `def withdraw(n)` -/
def Account.«withdraw» : MethodDef where
  name := "withdraw"
  params := ["n"]
  body := (.ite (.andOp (.binop .gt (.var "n") (.int 0)) (.binop .le (.var "n") (.ivar "@balance"))) (.seq (.ivarSet "@balance" (.binop .sub (.ivar "@balance") (.var "n"))) (.bool true)) (.bool false))

/-- `class Account` の `def transfer(to, n)` -/
def Account.«transfer» : MethodDef where
  name := "transfer"
  params := ["to", "n"]
  body := (.ite (.send .self "withdraw" [(.var "n")]) (.send (.var "to") "deposit" [(.var "n")]) (.bool false))

/-- `class Account` -/
def «Account» : ClassDef where
  name := "Account"
  members := [.reader "balance", .defn Account.«initialize», .defn Account.«deposit», .defn Account.«withdraw», .defn Account.«transfer»]

/-- `lib/account.rb` のプログラム全体。 -/
def program : Program := [
  .classDef «Account»,
  .expr (.assign "a" (.new "Account" [(.int 100)])),
  .expr (.assign "b" (.new "Account" [(.int 20)])),
  .expr (.puts [(.send (.var "a") "deposit" [(.int 50)])]),
  .expr (.puts [(.send (.var "a") "deposit" [(.int (-5))])]),
  .expr (.puts [(.send (.var "a") "withdraw" [(.int 30)])]),
  .expr (.puts [(.send (.var "a") "withdraw" [(.int 500)])]),
  .expr (.puts [(.send (.var "a") "transfer" [(.var "b"), (.int 70)])]),
  .expr (.puts [(.send (.var "a") "transfer" [(.var "b"), (.int 1000)])]),
  .expr (.puts [(.send (.var "a") "balance" [])]),
  .expr (.puts [(.send (.var "b") "balance" [])]),
  .expr (.puts [(.binop .add (.send (.var "a") "balance" []) (.send (.var "b") "balance" []))])]

end SpinelSem.FromRuby.Account

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.Account.Code

open SpinelSem

set_option linter.unusedVariables false in
/-- `class Account` の `def initialize(balance)` を翻訳した Lean のコード。 -/
def Account.«initialize» (call : Callee) : RubyM Value := do
  ivarSet "@balance" (← var "balance")

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Account.«initialize_eq» (call : Callee) : denote call Account.Account.«initialize».body = Account.«initialize» call := by
  simp only [Account.Account.«initialize», Account.«initialize», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Account` の `def deposit(n)` を翻訳した Lean のコード。 -/
def Account.«deposit» (call : Callee) : RubyM Value := do
  if (← binop .gt (← var "n") (← lit 0)).truthy then
    let _ ← ivarSet "@balance" (← binop .add (← ivar "@balance") (← var "n"))
    pure (.bool true)
  else
    pure (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Account.«deposit_eq» (call : Callee) : denote call Account.Account.«deposit».body = Account.«deposit» call := by
  simp only [Account.Account.«deposit», Account.«deposit», denote_unfold] <;> rfl

set_option linter.unusedVariables false in
/-- `class Account` の `def withdraw(n)` を翻訳した Lean のコード。 -/
def Account.«withdraw» (call : Callee) : RubyM Value := do
  if (← andM (do binop .gt (← var "n") (← lit 0)) (do binop .le (← var "n") (← ivar "@balance"))).truthy then
    let _ ← ivarSet "@balance" (← binop .sub (← ivar "@balance") (← var "n"))
    pure (.bool true)
  else
    pure (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Account.«withdraw_eq» (call : Callee) : denote call Account.Account.«withdraw».body = Account.«withdraw» call := by
  simp only [Account.Account.«withdraw», Account.«withdraw», denote_unfold] <;> rfl

/-- `class Account` の `def transfer(to, n)` を翻訳した Lean のコード。 -/
def Account.«transfer» (call : Callee) : RubyM Value := do
  if (← dispatch call (← selfVal) "withdraw" [← var "n"]).truthy then
    dispatch call (← var "to") "deposit" [← var "n"]
  else
    pure (.bool false)

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem Account.«transfer_eq» (call : Callee) : denote call Account.Account.«transfer».body = Account.«transfer» call := by
  simp only [Account.Account.«transfer», Account.«transfer», denote_unfold] <;> rfl

end SpinelSem.FromRuby.Account.Code
