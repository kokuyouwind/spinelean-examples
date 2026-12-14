import SpinelSem.SpecSupport
import Proofs.Gen.Account
import SpinelSem.HeapLemmas
import SpinelSem.LogicLemmas

/-!
# lib/account.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Account.Code.<メソッド名>`）と、
それが評価器と一致すること（`Account.Code.<メソッド名>_eq`）は `Proofs/Gen/Account.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Account

open SpinelSem SpinelSem.FromRuby

/-- **lib/account.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Account.program =
      { stdout := "true\nfalse\ntrue\nfalse\ntrue\nfalse\n50\n90\n140\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

open SpinelSem.FromRuby

/-!
### インスタンス変数を書き換えるクラス

`@balance` を `initialize` の外（`deposit`・`withdraw`）でも書き換えるので、`Account` のオブジェクトはヒープに置かれる。
口座は「番地 `r` のオブジェクトの `@balance` が整数 `b`」（`BalanceAt st.heap r b`）として渡す。
メソッドを呼んだあとの状態は `Moved st st' r b'` で書く: ローカル変数と出力は同じ、番地 `r` の残高が `b'` になり、
ほかの番地は変わらない。

前提: Spinel モードでは新しい残高が int64 に収まる（`Fits c.mode`）。
-/

/-- `Account` を定義した後のメソッド表。 -/
abbrev ms : Methods := Account.«Account».toMethods

/-- 番地 `r` の口座の残高が `b`。 -/
def BalanceAt (h : Heap) (r : Nat) (b : Int) : Prop :=
  ∃ fs, fieldsGet h r = some fs ∧ Env.lookup fs "@balance" = .int b

/-- 呼ぶ前 `st` と呼んだあと `st'` の関係: 番地 `r` の残高が `b'` になり、ローカル変数・出力・ほかの番地は変わらない。 -/
def Moved (st st' : St) (r : Nat) (b' : Int) : Prop :=
  st'.env = st.env ∧ st'.out = st.out ∧ st'.heap.length = st.heap.length ∧ BalanceAt st'.heap r b' ∧
    ∀ q, q ≠ r → st'.heap[q]? = st.heap[q]?

/-- `deposit(n)` の仕様: 受け付けたか と 新しい残高。 -/
def depositSpec (b n : Int) : Bool × Int := if 0 < n then (true, b + n) else (false, b)

/-- `withdraw(n)` の仕様: 受け付けたか と 新しい残高。 -/
def withdrawSpec (b n : Int) : Bool × Int := if 0 < n ∧ n ≤ b then (true, b - n) else (false, b)

/-- `let _ ← x; pure v` は simp で `(fun _ => v) <$> x` になる。それを実行の形に戻す。 -/
theorem map_run {α β : Type} (f : α → β) (x : RubyM α) (c : Ctx) (st : St) :
    (f <$> x) c st = bindO (x c st) (fun a s => (.ok (f a), s)) := by
  rw [← bind_pure_comp]; rfl

/-- 残高を書き換えた状態は `Moved` を満たす。 -/
theorem moved_set {st : St} {r : Nat} {fs : List (String × Value)} (hf : fieldsGet st.heap r = some fs) (b' : Int) :
    Moved st { st with heap := st.heap.set r (.fields (Env.set fs "@balance" (.int b'))) } r b' := by
  have hrl := fieldsGet_lt hf
  refine ⟨rfl, rfl, by simp, ⟨_, fieldsGet_set_self hrl _, by simp [Env.lookup_set_self]⟩, ?_⟩
  intro q hq
  simp [Ne.symm hq]

/-- 何も変えない状態は `Moved` を満たす。 -/
theorem moved_refl {st : St} {r : Nat} {b : Int} (hB : BalanceAt st.heap r b) : Moved st st r b :=
  ⟨rfl, rfl, rfl, hB, fun _ _ => rfl⟩

/-- **`deposit(n)` の仕様**: 正の額なら残高を `b + n` にして true、そうでなければ何も変えずに false。 -/
theorem deposit_call (r k : Nat) (b n : Int) (c : Ctx) (st : St) (hB : BalanceAt st.heap r b)
    (hfit : 0 < n → Fits c.mode (b + n)) :
    ∃ st', table ms (k + 1) (methodKey "Account" "deposit") [.ref "Account" r, .int n] c st =
      (.ok (.bool (depositSpec b n).1), st') ∧ Moved st st' r (depositSpec b n).2 := by
  obtain ⟨fs, hf, hb⟩ := hB
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Account" r), ("n", .int n)] = some r := rfl
  by_cases hn : 0 < n
  · let H : Heap := st.heap.set r (.fields (Env.set fs "@balance" (.int (b + n))))
    refine ⟨{ st with heap := H },
      table_call (m := { name := methodKey "Account" "deposit", params := [selfKey, "n"], body := Account.Account.«deposit».body })
        (st2 := { env := [(selfKey, .ref "Account" r), ("n", .int n)], out := st.out, heap := H, frames := st.frames }) rfl rfl ?_, ?_⟩
    · rw [Account.Code.Account.«deposit_eq»]
      simp [Account.Code.Account.«deposit», rubym, map_run, ivar, ivarSet, ivarO, ivarSetO, hr, Env.lookup_cons, selfKey, hf, hb,
        lit_run hc0, evalBinOp_gt, hn, evalBinOp_add (hfit hn), St.setHeap, H, depositSpec]
    · simpa [depositSpec, hn] using moved_set hf (b + n)
  · refine ⟨st, table_call_pure (m := { name := methodKey "Account" "deposit", params := [selfKey, "n"], body := Account.Account.«deposit».body })
      { st with env := [(selfKey, .ref "Account" r), ("n", .int n)] } rfl rfl ?_ rfl, ?_⟩
    · rw [Account.Code.Account.«deposit_eq»]
      simp [Account.Code.Account.«deposit», rubym, Env.lookup_cons, selfKey, lit_run hc0, evalBinOp_gt, hn, depositSpec]
    · simpa [depositSpec, hn] using moved_refl ⟨fs, hf, hb⟩

/-- **`withdraw(n)` の仕様**: 正の額で残高が足りるなら残高を `b - n` にして true、そうでなければ何も変えずに false。 -/
theorem withdraw_call (r k : Nat) (b n : Int) (c : Ctx) (st : St) (hB : BalanceAt st.heap r b)
    (hfit : 0 < n → n ≤ b → Fits c.mode (b - n)) :
    ∃ st', table ms (k + 1) (methodKey "Account" "withdraw") [.ref "Account" r, .int n] c st =
      (.ok (.bool (withdrawSpec b n).1), st') ∧ Moved st st' r (withdrawSpec b n).2 := by
  obtain ⟨fs, hf, hb⟩ := hB
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hr : curRef [("self", .ref "Account" r), ("n", .int n)] = some r := rfl
  by_cases hok : 0 < n ∧ n ≤ b
  · let H : Heap := st.heap.set r (.fields (Env.set fs "@balance" (.int (b - n))))
    refine ⟨{ st with heap := H },
      table_call (m := { name := methodKey "Account" "withdraw", params := [selfKey, "n"], body := Account.Account.«withdraw».body })
        (st2 := { env := [(selfKey, .ref "Account" r), ("n", .int n)], out := st.out, heap := H, frames := st.frames }) rfl rfl ?_, ?_⟩
    · rw [Account.Code.Account.«withdraw_eq»]
      simp [Account.Code.Account.«withdraw», rubym, andM_run, map_run, ivar, ivarSet, ivarO, ivarSetO, hr, Env.lookup_cons,
        selfKey, hf, hb, lit_run hc0, evalBinOp_gt, evalBinOp_le, hok.1, hok.2, evalBinOp_sub (hfit hok.1 hok.2),
        St.setHeap, H, withdrawSpec]
    · simpa [withdrawSpec, hok] using moved_set hf (b - n)
  · refine ⟨st, table_call_pure (m := { name := methodKey "Account" "withdraw", params := [selfKey, "n"], body := Account.Account.«withdraw».body })
      { st with env := [(selfKey, .ref "Account" r), ("n", .int n)] } rfl rfl ?_ rfl, ?_⟩
    · rw [Account.Code.Account.«withdraw_eq»]
      by_cases hn : 0 < n
      · have hnb : ¬ n ≤ b := fun h => hok ⟨hn, h⟩
        simp [Account.Code.Account.«withdraw», rubym, andM_run, ivar, ivarO, hr, Env.lookup_cons, selfKey, hf, hb,
          lit_run hc0, evalBinOp_gt, evalBinOp_le, hn, hnb, withdrawSpec]
      · simp [Account.Code.Account.«withdraw», rubym, andM_run, Env.lookup_cons, selfKey, lit_run hc0, evalBinOp_gt, hn,
          withdrawSpec]
    · simpa [withdrawSpec, hok] using moved_refl ⟨fs, hf, hb⟩

/-- 出金で残高は負にならない: 残高が 0 以上なら、出金したあとも 0 以上。 -/
theorem withdraw_nonneg (b n : Int) (hb : 0 ≤ b) : 0 ≤ (withdrawSpec b n).2 := by
  unfold withdrawSpec; split <;> simp_all <;> omega

/-- `transfer(to, n)` の仕様: 受け付けたか、送金元と送金先の新しい残高。 -/
def transferSpec (b1 b2 n : Int) : Bool × Int × Int :=
  if 0 < n ∧ n ≤ b1 then (true, b1 - n, b2 + n) else (false, b1, b2)

/-- 番地 `q` が書き換わっていなければ、そこの残高もそのまま。 -/
theorem balanceAt_of_eq {h h' : Heap} {q : Nat} {b : Int} (he : h'[q]? = h[q]?) (hB : BalanceAt h q b) : BalanceAt h' q b := by
  obtain ⟨fs, hf, hb⟩ := hB
  exact ⟨fs, by unfold fieldsGet at hf ⊢; rw [he]; exact hf, hb⟩

/-- **`transfer(to, n)` の仕様**: 別の口座 `to` へ送金する。`withdraw(n)` が通れば、送金元を `b1 - n`、
送金先を `b2 + n` にして true（`to.deposit(n)` の結果）。通らなければ何も変えずに false。ほかの番地・出力・ローカル変数は変えない。 -/
theorem transfer_call (r s k : Nat) (b1 b2 n : Int) (c : Ctx) (st : St) (hrs : r ≠ s)
    (hB1 : BalanceAt st.heap r b1) (hB2 : BalanceAt st.heap s b2)
    (hfit1 : 0 < n → n ≤ b1 → Fits c.mode (b1 - n)) (hfit2 : 0 < n → n ≤ b1 → Fits c.mode (b2 + n)) :
    ∃ st', table ms (k + 2) (methodKey "Account" "transfer") [.ref "Account" r, .ref "Account" s, .int n] c st =
      (.ok (.bool (transferSpec b1 b2 n).1), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.heap.length = st.heap.length ∧
      BalanceAt st'.heap r (transferSpec b1 b2 n).2.1 ∧ BalanceAt st'.heap s (transferSpec b1 b2 n).2.2 ∧
      ∀ q, q ≠ r → q ≠ s → st'.heap[q]? = st.heap[q]? := by
  let E : Env := [(selfKey, .ref "Account" r), ("to", .ref "Account" s), ("n", .int n)]
  let S : St := { st with env := E }
  obtain ⟨st1, hw, hm1⟩ := withdraw_call r k b1 n c S hB1 hfit1
  obtain ⟨he1, ho1, hl1, hB1', hq1⟩ := hm1
  have hself : selfVal c S = (.ok (.ref "Account" r), S) := by simp [S, E, selfVal, evalSelf, liftE, selfKey]
  have hdw : dispatch (table ms (k + 1)) (.ref "Account" r) "withdraw" [.int n] c S = _ :=
    (dispatch_ref (cls := "Account") (f := "withdraw") _ r (by simp) (by simp) (by simp) _).trans hw
  by_cases hok : 0 < n ∧ n ≤ b1
  · have hB2' : BalanceAt st1.heap s b2 := balanceAt_of_eq (hq1 s (Ne.symm hrs)) hB2
    obtain ⟨st2, hd, hm2⟩ := deposit_call s k b2 n c st1 hB2' (fun _ => hfit2 hok.1 hok.2)
    obtain ⟨he2, ho2, hl2, hB2'', hq2⟩ := hm2
    have hdd : dispatch (table ms (k + 1)) (.ref "Account" s) "deposit" [.int n] c st1 = _ :=
      (dispatch_ref (cls := "Account") (f := "deposit") _ s (by simp) (by simp) (by simp) _).trans hd
    refine ⟨{ st2 with env := st.env, frames := st.frames },
      table_call (m := { name := methodKey "Account" "transfer", params := [selfKey, "to", "n"], body := Account.Account.«transfer».body })
        (st2 := st2) rfl rfl ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · show denote (table ms (k + 1)) Account.Account.«transfer».body c S = _
      rw [Account.Code.Account.«transfer_eq»]
      have hn1 : var "n" c S = (.ok (.int n), S) := rfl
      have hto : var "to" c st1 = (.ok (.ref "Account" s), st1) := by rw [var_run, he1]; rfl
      have hn2 : var "n" c st1 = (.ok (.int n), st1) := by rw [var_run, he1]; rfl
      simp only [Account.Code.Account.«transfer», RubyM.bind_run, hself, hn1, bindO_ok, hdw, withdrawSpec, hok,
        truthy_bool, transferSpec]
      simp only [and_self, ite_true, RubyM.bind_run, hto, hn2, bindO_ok, hdd]
      simp [depositSpec, hok.1]
    · show st2.out = st.out; rw [ho2, ho1]
    · show st2.heap.length = st.heap.length; rw [hl2, hl1]
    · have := balanceAt_of_eq (hq2 r hrs) hB1'
      simpa [withdrawSpec, transferSpec, hok] using this
    · simpa [depositSpec, transferSpec, hok] using hB2''
    · intro q hqr hqs
      show st2.heap[q]? = st.heap[q]?
      rw [hq2 q hqs, hq1 q hqr]
  · refine ⟨{ st1 with env := st.env, frames := st.frames },
      table_call (m := { name := methodKey "Account" "transfer", params := [selfKey, "to", "n"], body := Account.Account.«transfer».body })
        (st2 := st1) rfl rfl ?_, rfl, ho1, hl1, ?_, ?_, ?_⟩
    · show denote (table ms (k + 1)) Account.Account.«transfer».body c S = _
      rw [Account.Code.Account.«transfer_eq»]
      have hn1 : var "n" c S = (.ok (.int n), S) := rfl
      simp only [Account.Code.Account.«transfer», RubyM.bind_run, hself, hn1, bindO_ok, hdw, withdrawSpec, hok, ite_false,
        truthy_bool, transferSpec]
      rfl
    · simpa [withdrawSpec, transferSpec, hok] using hB1'
    · have := balanceAt_of_eq (hq1 s (Ne.symm hrs)) hB2
      simpa [transferSpec, hok] using this
    · exact fun q hqr _ => hq1 q hqr

/-- 送金しても2つの口座の残高の合計は変わらない。 -/
theorem transfer_total (b1 b2 n : Int) : (transferSpec b1 b2 n).2.1 + (transferSpec b1 b2 n).2.2 = b1 + b2 := by
  unfold transferSpec; split <;> simp <;> omega

/-- 送金しても残高は負にならない: 2つの口座の残高が 0 以上なら、送金したあとも 0 以上。 -/
theorem transfer_nonneg (b1 b2 n : Int) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) :
    0 ≤ (transferSpec b1 b2 n).2.1 ∧ 0 ≤ (transferSpec b1 b2 n).2.2 := by
  unfold transferSpec; split <;> simp_all <;> omega

end SpinelSem.Specs.Account
