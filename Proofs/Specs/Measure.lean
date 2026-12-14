import SpinelSem.SpecSupport
import Proofs.Gen.Measure
import SpinelSem.ObjectLemmas

/-!
# lib/measure.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Measure.Code.<メソッド名>`）と、
それが評価器と一致すること（`Measure.Code.<メソッド名>_eq`）は `Proofs/Gen/Measure.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Measure

open SpinelSem SpinelSem.FromRuby

/-- **lib/measure.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Measure.program =
      { stdout := "true\nfalse\nfalse\ntrue\nfalse\n21\n12\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/



/-!
### include したモジュールのメソッド

`include Measure` は、モジュールのメソッドをクラスの名前で写してメソッド表に入れる形で表される（`Segment#fits_in?` の本体は
`Measure#fits_in?` の本体）。モジュールのメソッドが頼るのは、`self` と引数が `size` に整数で答えることだけ。
そこで、その約束を `SizeIs`（どの状態でも `size` が状態を変えずに `n` を返す）と書き、モジュールのメソッドの動きを
「`Measure` を include したどのクラスのオブジェクトでも」の形で一度示す（`fits_in_run`・`longer_than_run`・`scaled_run`）。
クラスごとの定理は、そのクラスの `size` が約束を守ること（`segment_size`・`word_size`）と組み合わせるだけになる。

`Segment` も `Word` も initialize の外でインスタンス変数を書き換えないので、オブジェクトはヒープに置かない値になる。

前提: Spinel モードでは区間の端と倍率の絶対値が 2^30 以下（`Small`）。単語の長さは 2^30 以下（`word_size` の前提）。
-/

/-- モジュールと2つのクラスを定義した後のメソッド表。 -/
abbrev ms : Methods :=
  Measure.«Word».methodsIn (Measure.«Segment».methodsIn (Measure.«Measure».methodsIn []) ++ Measure.«Measure».methodsIn []) ++
  (Measure.«Segment».methodsIn (Measure.«Measure».methodsIn []) ++ Measure.«Measure».methodsIn [])

/-- 区間 `[lo, hi)`。 -/
def segVal (lo hi : Int) : Value := .obj "Segment" [("@hi", .int hi), ("@lo", .int lo)]

/-- 単語 `t`。 -/
def wordVal (t : String) : Value := .obj "Word" [("@text", .str t)]

/-- `v.size` は、どの状態でも状態を変えずに `n` を返す（モジュールのメソッドが頼る約束）。 -/
def SizeIs (k : Nat) (v : Value) (n : Int) (c : Ctx) : Prop :=
  ∀ s : St, dispatch (table ms k) v "size" [] c s = (.ok (.int n), s)

/-- Spinel モードでは、どの数も絶対値が 2^30 以下。 -/
def Small (m : IntMode) (xs : List Int) : Prop := m = .cruby ∨ ∀ x ∈ xs, x.natAbs ≤ 2 ^ 30

theorem fits_natAbs {m : IntMode} {n : Int} (h : n.natAbs ≤ 2 ^ 63 - 1) : Fits m n :=
  fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)

theorem natAbs_mul_le {a b : Int} {A B : Nat} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) : (a * b).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

/-- モジュールのメソッド `f` を、クラス `cls` に写したもの。 -/
abbrev inMeasure (cls f : String) (m : MethodDef) : Prop :=
  ms.find? (methodKey cls f) = some { ClassMember.toMethod "Measure" (.defn m) with name := methodKey cls f }

/-- **`fits_in?(limit)`**（`Measure` のメソッド）: `size` が `n` のオブジェクトなら、`n ≤ limit`。 -/
theorem fits_in_run {cls : String} {k : Nat} {fs : List (String × Value)} {n limit : Int} {c : Ctx} {st : St}
    (hf : inMeasure cls "fits_in?" Measure.Measure.«fits_in?») (hsz : SizeIs (k + 1) (.obj cls fs) n c) :
    table ms (k + 2) (methodKey cls "fits_in?") [.obj cls fs, .int limit] c st = (.ok (.bool (decide (n ≤ limit))), st) := by
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, .obj cls fs), ("limit", .int limit)] } := ⟨_, rfl⟩
  have hself : selfVal c S = (.ok (.obj cls fs), S) := by simp [hS, selfVal, evalSelf, liftE, selfKey]
  have hl : var "limit" c S = (.ok (.int limit), S) := by rw [var_run, hS]; rfl
  refine table_call_pure S hf rfl ?_ (by rw [hS]) (by rw [hS]) (by with_unfolding_all rfl)
  have hS0 : ({ st with env := List.zip ({ ClassMember.toMethod "Measure" (.defn Measure.Measure.«fits_in?») with name := methodKey cls "fits_in?" } : MethodDef).params [.obj cls fs, .int limit] } : St) = S := by
    rw [hS]; rfl
  rw [hS0]
  show denote (table ms (k + 1)) Measure.Measure.«fits_in?».body c S = _
  rw [Measure.Code.Measure.«fits_in?_eq»]
  simp only [Measure.Code.Measure.«fits_in?», RubyM.bind_run, hself, bindO_ok, hsz S, hl, binop_int, evalBinOp_le, liftE_ok]

/-- **`longer_than?(other)`**（`Measure` のメソッド）: `size` が `n` と `n'` なら、`n > n'`。`other` はどのクラスでもよい。 -/
theorem longer_than_run {cls : String} {k : Nat} {fs : List (String × Value)} {w : Value} {n n' : Int} {c : Ctx} {st : St}
    (hf : inMeasure cls "longer_than?" Measure.Measure.«longer_than?») (hsz : SizeIs (k + 1) (.obj cls fs) n c)
    (hsz' : SizeIs (k + 1) w n' c) :
    table ms (k + 2) (methodKey cls "longer_than?") [.obj cls fs, w] c st = (.ok (.bool (decide (n > n'))), st) := by
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, .obj cls fs), ("other", w)] } := ⟨_, rfl⟩
  have hself : selfVal c S = (.ok (.obj cls fs), S) := by simp [hS, selfVal, evalSelf, liftE, selfKey]
  have ho : var "other" c S = (.ok w, S) := by rw [var_run, hS]; rfl
  refine table_call_pure S hf rfl ?_ (by rw [hS]) (by rw [hS]) (by with_unfolding_all rfl)
  have hS0 : ({ st with env := List.zip ({ ClassMember.toMethod "Measure" (.defn Measure.Measure.«longer_than?») with name := methodKey cls "longer_than?" } : MethodDef).params [.obj cls fs, w] } : St) = S := by
    rw [hS]; rfl
  rw [hS0]
  show denote (table ms (k + 1)) Measure.Measure.«longer_than?».body c S = _
  rw [Measure.Code.Measure.«longer_than?_eq»]
  simp only [Measure.Code.Measure.«longer_than?», RubyM.bind_run, hself, bindO_ok, hsz S, ho, hsz' S, binop_int, evalBinOp_gt,
    liftE_ok]

/-- **`scaled(x)`**（`Measure` のメソッド）: `size` が `n` なら、`n * x`。 -/
theorem scaled_run {cls : String} {k : Nat} {fs : List (String × Value)} {n x : Int} {c : Ctx} {st : St}
    (hf : inMeasure cls "scaled" Measure.Measure.«scaled») (hsz : SizeIs (k + 1) (.obj cls fs) n c) (hfit : Fits c.mode (n * x)) :
    table ms (k + 2) (methodKey cls "scaled") [.obj cls fs, .int x] c st = (.ok (.int (n * x)), st) := by
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, .obj cls fs), ("n", .int x)] } := ⟨_, rfl⟩
  have hself : selfVal c S = (.ok (.obj cls fs), S) := by simp [hS, selfVal, evalSelf, liftE, selfKey]
  have hx : var "n" c S = (.ok (.int x), S) := by rw [var_run, hS]; rfl
  refine table_call_pure S hf rfl ?_ (by rw [hS]) (by rw [hS]) (by with_unfolding_all rfl)
  have hS0 : ({ st with env := List.zip ({ ClassMember.toMethod "Measure" (.defn Measure.Measure.«scaled») with name := methodKey cls "scaled" } : MethodDef).params [.obj cls fs, .int x] } : St) = S := by
    rw [hS]; rfl
  rw [hS0]
  show denote (table ms (k + 1)) Measure.Measure.«scaled».body c S = _
  rw [Measure.Code.Measure.«scaled_eq»]
  simp only [Measure.Code.Measure.«scaled», RubyM.bind_run, hself, bindO_ok, hsz S, hx, binop_int, evalBinOp_mul hfit, liftE_ok]

/-- **`Segment#size`**: `hi - lo`。`Segment` は `Measure` の約束を守る。 -/
theorem segment_size (k : Nat) (lo hi : Int) (c : Ctx) (hfit : Fits c.mode (hi - lo)) :
    SizeIs (k + 2) (segVal lo hi) (hi - lo) c := by
  intro st
  rw [segVal, dispatch_obj _ _ _ (by simp)]
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, segVal lo hi)] } := ⟨_, rfl⟩
  have hself : selfVal c S = (.ok (segVal lo hi), S) := by simp [hS, selfVal, evalSelf, liftE, selfKey]
  refine table_call_pure S (m := ClassMember.toMethod "Segment" (.defn Measure.Segment.«size»)) (by with_unfolding_all rfl) rfl ?_
    (by rw [hS]) (by rw [hS]) (by with_unfolding_all rfl)
  have hS0 : ({ st with env := List.zip (ClassMember.toMethod "Segment" (.defn Measure.Segment.«size»)).params [.obj "Segment" [("@hi", .int hi), ("@lo", .int lo)]] } : St) = S := by
    rw [hS]; rfl
  rw [hS0]
  show denote (table ms (k + 1)) Measure.Segment.«size».body c S = _
  rw [Measure.Code.Segment.«size_eq»]
  simp only [Measure.Code.Segment.«size», RubyM.bind_run, hself, bindO_ok, segVal,
    dispatch_reader (by simp) (show ms.find? (methodKey "Segment" "hi") = some (ClassMember.toMethod "Segment" (.reader "hi")) by with_unfolding_all rfl),
    dispatch_reader (by simp) (show ms.find? (methodKey "Segment" "lo") = some (ClassMember.toMethod "Segment" (.reader "lo")) by with_unfolding_all rfl),
    show Env.lookup [("@hi", .int hi), ("@lo", .int lo)] ("@" ++ "hi") = .int hi from rfl,
    show Env.lookup [("@hi", .int hi), ("@lo", .int lo)] ("@" ++ "lo") = .int lo from rfl,
    binop_int, evalBinOp_sub hfit, liftE_ok]

/-- **`Word#size`**: 文字数。`Word` も `Measure` の約束を守る。 -/
theorem word_size (k : Nat) (t : String) (c : Ctx) :
    SizeIs (k + 2) (wordVal t) t.length c := by
  intro st
  rw [wordVal, dispatch_obj _ _ _ (by simp)]
  obtain ⟨S, hS⟩ : ∃ S : St, S = { st with env := [(selfKey, wordVal t)] } := ⟨_, rfl⟩
  have hself : selfVal c S = (.ok (wordVal t), S) := by simp [hS, selfVal, evalSelf, liftE, selfKey]
  refine table_call_pure S (m := ClassMember.toMethod "Word" (.defn Measure.Word.«size»)) (by with_unfolding_all rfl) rfl ?_
    (by rw [hS]) (by rw [hS]) (by with_unfolding_all rfl)
  have hS0 : ({ st with env := List.zip (ClassMember.toMethod "Word" (.defn Measure.Word.«size»)).params [.obj "Word" [("@text", .str t)]] } : St) = S := by
    rw [hS]; rfl
  rw [hS0]
  show denote (table ms (k + 1)) Measure.Word.«size».body c S = _
  rw [Measure.Code.Word.«size_eq»]
  simp only [Measure.Code.Word.«size», RubyM.bind_run, hself, bindO_ok, wordVal,
    dispatch_reader (by simp) (show ms.find? (methodKey "Word" "text") = some (ClassMember.toMethod "Word" (.reader "text")) by with_unfolding_all rfl),
    show Env.lookup [("@text", .str t)] ("@" ++ "text") = .str t from rfl]
  simp only [dispatch, dispatchO, show strArrNames.contains "length" = false by decide, reHashArgs]
  simp only [primSendO, show (Value.str t).className = "String" from rfl, show isBuiltinMethod "String" "length" = true by decide]
  rfl

/-- **`Segment.new(lo, hi)`**: `@lo = lo`・`@hi = hi` の `Segment`。 -/
theorem segment_new (k : Nat) (lo hi : Int) (c : Ctx) (st : St) :
    newObj (table ms (k + 2)) "Segment" [.int lo, .int hi] c st = (.ok (segVal lo hi), st) := by
  rw [newObj, show ctorName "Segment" = "Segment#initialize" from rfl]
  refine table_call_pure { st with env := [(ctorKey, segVal lo hi), ("lo", .int lo), ("hi", .int hi)] }
    (m := ClassMember.toMethod "Segment" (.defn Measure.Segment.«initialize»)) (by with_unfolding_all rfl) rfl ?_ rfl rfl
    (by with_unfolding_all rfl)
  have hinit : Measure.Segment.«initialize».name = "initialize" := rfl
  have hp : Measure.Segment.«initialize».params = ["lo", "hi"] := rfl
  simp only [ClassMember.toMethod, hinit, hp, ite_true, List.zip_cons_cons, List.zip_nil_right, denote_seq]
  rw [Measure.Code.Segment.«initialize_eq»]
  simp only [Measure.Code.Segment.«initialize», RubyM.bind_run, var_run, bindO_ok]
  rw [ivarSet_run_of _ _ (cls := "Segment") (fs := []) rfl]
  simp only [bindO_ok]
  rw [ivarSet_run_of _ _ (cls := "Segment") (fs := [("@lo", Env.lookup [(ctorKey, .obj "Segment" []), ("lo", .int lo), ("hi", .int hi)] "lo")]) rfl]
  simp only [bindO_ok]
  show (var ctorKey c _ : Outcome Value) = _
  rw [var_run]
  simp [Env.set, Env.lookup, List.lookup, ctorKey, segVal]

/-- **`Word.new(t)`**: `@text = t` の `Word`。 -/
theorem word_new (k : Nat) (t : String) (c : Ctx) (st : St) :
    newObj (table ms (k + 2)) "Word" [.str t] c st = (.ok (wordVal t), st) := by
  rw [newObj, show ctorName "Word" = "Word#initialize" from rfl]
  refine table_call_pure { st with env := [(ctorKey, wordVal t), ("text", .str t)] }
    (m := ClassMember.toMethod "Word" (.defn Measure.Word.«initialize»)) (by with_unfolding_all rfl) rfl ?_ rfl rfl
    (by with_unfolding_all rfl)
  have hinit : Measure.Word.«initialize».name = "initialize" := rfl
  have hp : Measure.Word.«initialize».params = ["text"] := rfl
  simp only [ClassMember.toMethod, hinit, hp, ite_true, List.zip_cons_cons, List.zip_nil_right, denote_seq]
  rw [Measure.Code.Word.«initialize_eq»]
  simp only [Measure.Code.Word.«initialize», RubyM.bind_run, var_run, bindO_ok]
  rw [ivarSet_run_of _ _ (cls := "Word") (fs := []) rfl]
  simp only [bindO_ok]
  show (var ctorKey c _ : Outcome Value) = _
  rw [var_run]
  simp [Env.set, Env.lookup, List.lookup, ctorKey, wordVal]

/-! #### クラスごとの定理（モジュールのメソッドの定理に、クラスの `size` を渡すだけ） -/

theorem fits_sub {m : IntMode} {lo hi : Int} (hs : Small m [lo, hi]) : Fits m (hi - lo) := by
  rcases hs with h | h
  · exact .inl h
  · exact fits_natAbs (by have := h lo (by simp); have := h hi (by simp); omega)

/-- **`Segment#fits_in?(limit)`**: 区間の長さ `hi - lo` が `limit` 以下か。 -/
theorem segment_fits_in (k : Nat) (lo hi limit : Int) (c : Ctx) (st : St) (hs : Small c.mode [lo, hi]) :
    table ms (k + 3) (methodKey "Segment" "fits_in?") [segVal lo hi, .int limit] c st =
      (.ok (.bool (decide (hi - lo ≤ limit))), st) :=
  fits_in_run (by with_unfolding_all rfl) (segment_size k lo hi c (fits_sub hs))

/-- **`Word#fits_in?(limit)`**: 単語の文字数が `limit` 以下か。 -/
theorem word_fits_in (k : Nat) (t : String) (limit : Int) (c : Ctx) (st : St) :
    table ms (k + 3) (methodKey "Word" "fits_in?") [wordVal t, .int limit] c st =
      (.ok (.bool (decide ((t.length : Int) ≤ limit))), st) :=
  fits_in_run (by with_unfolding_all rfl) (word_size k t c)

/-- **`Segment#longer_than?(word)`**: 別のクラス（`Word`）のオブジェクトとも、`size` どうしで比べる。 -/
theorem segment_longer_than_word (k : Nat) (lo hi : Int) (t : String) (c : Ctx) (st : St) (hs : Small c.mode [lo, hi]) :
    table ms (k + 3) (methodKey "Segment" "longer_than?") [segVal lo hi, wordVal t] c st =
      (.ok (.bool (decide (hi - lo > t.length))), st) :=
  longer_than_run (by with_unfolding_all rfl) (segment_size k lo hi c (fits_sub hs)) (word_size k t c)

/-- **`Word#longer_than?(segment)`**: 逆向きの比べ方。 -/
theorem word_longer_than_segment (k : Nat) (lo hi : Int) (t : String) (c : Ctx) (st : St) (hs : Small c.mode [lo, hi]) :
    table ms (k + 3) (methodKey "Word" "longer_than?") [wordVal t, segVal lo hi] c st =
      (.ok (.bool (decide ((t.length : Int) > hi - lo))), st) :=
  longer_than_run (by with_unfolding_all rfl) (word_size k t c) (segment_size k lo hi c (fits_sub hs))

/-- **`Segment#scaled(x)`**: `(hi - lo) * x`。 -/
theorem segment_scaled (k : Nat) (lo hi x : Int) (c : Ctx) (st : St) (hs : Small c.mode [lo, hi, x]) :
    table ms (k + 3) (methodKey "Segment" "scaled") [segVal lo hi, .int x] c st = (.ok (.int ((hi - lo) * x)), st) := by
  have hs2 : Small c.mode [lo, hi] := hs.imp id fun h y hy => h y (by simp at hy ⊢; omega)
  refine scaled_run (by with_unfolding_all rfl) (segment_size k lo hi c (fits_sub hs2)) ?_
  rcases hs with h | h
  · exact .inl h
  · refine fits_natAbs ?_
    have := natAbs_mul_le (A := 2 ^ 31) (B := 2 ^ 30) (a := hi - lo) (b := x)
      (by have := h lo (by simp); have := h hi (by simp); omega) (h x (by simp))
    omega

/-- **`Word#scaled(x)`**: 文字数 × `x`。 -/
theorem word_scaled (k : Nat) (t : String) (x : Int) (c : Ctx) (st : St) (hs : Small c.mode [t.length, x]) :
    table ms (k + 3) (methodKey "Word" "scaled") [wordVal t, .int x] c st = (.ok (.int (t.length * x)), st) := by
  refine scaled_run (by with_unfolding_all rfl) (word_size k t c) ?_
  rcases hs with h | h
  · exact .inl h
  · exact fits_natAbs (by have := natAbs_mul_le (h t.length (by simp)) (h x (by simp)); omega)

/-- 2つのオブジェクトの `longer_than?` は、両方 true にはならない（`size` が整数であることだけから従う）。 -/
theorem longer_than_asymm (n n' : Int) : ¬ (decide (n > n') = true ∧ decide (n' > n) = true) := by
  simp only [decide_eq_true_eq]; omega

end SpinelSem.Specs.Measure
