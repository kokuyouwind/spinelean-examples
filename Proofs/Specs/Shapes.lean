import SpinelSem.SpecSupport
import Proofs.Gen.Shapes
import SpinelSem.ObjectLemmas

/-!
# lib/shapes.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`Shapes.Code.<メソッド名>`）と、
それが評価器と一致すること（`Shapes.Code.<メソッド名>_eq`）は `Proofs/Gen/Shapes.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.Shapes

open SpinelSem SpinelSem.FromRuby

/-- **lib/shapes.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel Shapes.program =
      { stdout := "12\n25\n20\n28\n32\ntrue\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 継承・オーバーライド・super

`Rect` を継承した `Square`（initialize だけを書いて `super(s, s)` で親に任せる）と `Frame`（initialize で `super(w, h)` を呼び、
`area` をオーバーライドして `super` で外側の面積を使う）。どれも initialize の外でインスタンス変数を書き換えないので、
オブジェクトはヒープに置かない値（`.obj クラス名 フィールド`）になる。

継承は、親のメソッドを子のクラスの名前で写してメソッド表に入れる形で表される（`Square#area` の本体は `Rect#area` の本体）。
そこで、`Rect#area`・`Rect#perimeter`・`Rect#initialize` の本体の動きを「どのクラスのオブジェクトで呼んでも」の形で一度示し
（`area_run`・`perimeter_run`・`rect_init_run`）、クラスごとの定理はそれを使う。

前提: Spinel モードでは縦・横・縁の幅の絶対値が 2^29 以下（`Small`。途中の計算が int64 に収まる）。
-/

/-- 3つのクラスを定義した後のメソッド表。 -/
abbrev ms : Methods :=
  Shapes.«Frame».methodsIn (Shapes.«Square».methodsIn (Shapes.«Rect».methodsIn []) ++ Shapes.«Rect».methodsIn []) ++
  (Shapes.«Square».methodsIn (Shapes.«Rect».methodsIn []) ++ Shapes.«Rect».methodsIn [])

/-- 縦横が `w` × `h` のオブジェクト（`Rect` と、`Rect` の initialize で作る `Square`）。 -/
def rectVal (cls : String) (w h : Int) : Value := .obj cls [("@h", .int h), ("@w", .int w)]

/-- 外側が `w` × `h` で、縁の幅が `t` の `Frame`。 -/
def frameVal (w h t : Int) : Value := .obj "Frame" [("@t", .int t), ("@h", .int h), ("@w", .int w)]

/-- Spinel モードでは、どの数も絶対値が 2^29 以下。 -/
def Small (m : IntMode) (xs : List Int) : Prop := m = .cruby ∨ ∀ x ∈ xs, x.natAbs ≤ 2 ^ 29

theorem fits_natAbs {m : IntMode} {n : Int} (h : n.natAbs ≤ 2 ^ 63 - 1) : Fits m n :=
  fits_of_le (by simp [int64Min]; omega) (by simp [int64Max]; omega)

theorem natAbs_mul_le {a b : Int} {A B : Nat} (ha : a.natAbs ≤ A) (hb : b.natAbs ≤ B) : (a * b).natAbs ≤ A * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

/-- `Small` から、途中の値が int64 に収まることを示す: 絶対値の上界 `B` が 2^63 - 1 以下なら収まる。 -/
theorem fits_of_small {m : IntMode} {xs : List Int} {n : Int} (hs : Small m xs)
    (hb : (∀ x ∈ xs, x.natAbs ≤ 2 ^ 29) → n.natAbs ≤ 2 ^ 63 - 1) : Fits m n := by
  rcases hs with h | h
  · exact .inl h
  · exact fits_natAbs (hb h)

/-- メソッドの本体を、レシーバ `self` だけを入れた状態で動かす。`table_call_pure` に渡す状態を名前で持つ。 -/
theorem self_state (cls : String) (fs : List (String × Value)) (c : Ctx) (st : St) :
    ∃ S : St, S = { st with env := [(selfKey, .obj cls fs)] } ∧ selfVal c S = (.ok (.obj cls fs), S) :=
  ⟨_, rfl, by simp [selfVal, evalSelf, liftE, selfKey]⟩

/-- `Rect#area` の本体を名前 `f` で、クラス `cls` のオブジェクトについて呼ぶと、`w * h`。 -/
theorem area_run {cls f : String} {k : Nat} {fs : List (String × Value)} {w h : Int} {c : Ctx} {st : St}
    (hf : ms.find? f = some { ClassMember.toMethod "Rect" (.defn Shapes.Rect.«area») with name := f })
    (hw : ms.find? (methodKey cls "w") = some (ClassMember.toMethod cls (.reader "w")))
    (hh : ms.find? (methodKey cls "h") = some (ClassMember.toMethod cls (.reader "h")))
    (hlw : Env.lookup fs "@w" = .int w) (hlh : Env.lookup fs "@h" = .int h) (hfit : Fits c.mode (w * h)) :
    table ms (k + 2) f [.obj cls fs] c st = (.ok (.int (w * h)), st) := by
  obtain ⟨S, hS, hself⟩ := self_state cls fs c st
  refine table_call_pure S hf rfl ?_ (by rw [hS]) (by rw [hS]) (by with_unfolding_all rfl)
  have hS0 : ({ st with env := List.zip ({ ClassMember.toMethod "Rect" (.defn Shapes.Rect.«area») with name := f } : MethodDef).params [.obj cls fs] } : St) = S := by
    rw [hS]; rfl
  rw [hS0]
  show denote (table ms (k + 1)) Shapes.Rect.«area».body c S = _
  rw [Shapes.Code.Rect.«area_eq»]
  simp only [Shapes.Code.Rect.«area», RubyM.bind_run, hself, bindO_ok, dispatch_reader (by simp) hw, dispatch_reader (by simp) hh,
    show ("@" ++ "w") = "@w" from rfl, show ("@" ++ "h") = "@h" from rfl, hlw, hlh, binop_int, evalBinOp_mul hfit, liftE_ok]

/-- `Rect#perimeter` の本体を名前 `f` で、クラス `cls` のオブジェクトについて呼ぶと、`2 * (w + h)`。 -/
theorem perimeter_run {cls f : String} {k : Nat} {fs : List (String × Value)} {w h : Int} {c : Ctx} {st : St}
    (hf : ms.find? f = some { ClassMember.toMethod "Rect" (.defn Shapes.Rect.«perimeter») with name := f })
    (hw : ms.find? (methodKey cls "w") = some (ClassMember.toMethod cls (.reader "w")))
    (hh : ms.find? (methodKey cls "h") = some (ClassMember.toMethod cls (.reader "h")))
    (hlw : Env.lookup fs "@w" = .int w) (hlh : Env.lookup fs "@h" = .int h)
    (hf1 : Fits c.mode (w + h)) (hf2 : Fits c.mode (2 * (w + h))) :
    table ms (k + 2) f [.obj cls fs] c st = (.ok (.int (2 * (w + h))), st) := by
  obtain ⟨S, hS, hself⟩ := self_state cls fs c st
  refine table_call_pure S hf rfl ?_ (by rw [hS]) (by rw [hS]) (by with_unfolding_all rfl)
  have hS0 : ({ st with env := List.zip ({ ClassMember.toMethod "Rect" (.defn Shapes.Rect.«perimeter») with name := f } : MethodDef).params [.obj cls fs] } : St) = S := by
    rw [hS]; rfl
  rw [hS0]
  show denote (table ms (k + 1)) Shapes.Rect.«perimeter».body c S = _
  rw [Shapes.Code.Rect.«perimeter_eq»]
  have h2 : Fits c.mode 2 := fits_of_le (by decide) (by decide)
  simp only [Shapes.Code.Rect.«perimeter», RubyM.bind_run, lit_run h2, hself, bindO_ok, dispatch_reader (by simp) hw,
    dispatch_reader (by simp) hh, show ("@" ++ "w") = "@w" from rfl, show ("@" ++ "h") = "@h" from rfl, hlw, hlh, binop_int,
    evalBinOp_add hf1, evalBinOp_mul hf2, liftE_ok]

/-- `Rect#initialize` を、作りかけのクラス `cls` のオブジェクトで呼ぶと、`@w`・`@h` を入れたオブジェクトを返す（`super(w, h)` もこれ）。 -/
theorem rect_init_run (cls : String) (k : Nat) (w h : Int) (c : Ctx) (st : St) :
    table ms (k + 1) "Rect#initialize" [.obj cls [], .int w, .int h] c st = (.ok (rectVal cls w h), st) := by
  refine table_call_pure { st with env := [(ctorKey, .obj cls [("@h", .int h), ("@w", .int w)]), ("w", .int w), ("h", .int h)] }
    (m := ClassMember.toMethod "Rect" (.defn Shapes.Rect.«initialize»)) (by with_unfolding_all rfl) rfl ?_ rfl rfl
    (by with_unfolding_all rfl)
  have hinit : Shapes.Rect.«initialize».name = "initialize" := rfl
  have hp : Shapes.Rect.«initialize».params = ["w", "h"] := rfl
  simp only [ClassMember.toMethod, hinit, hp, ite_true, List.zip_cons_cons, List.zip_nil_right, denote_seq]
  rw [Shapes.Code.Rect.«initialize_eq»]
  simp only [Shapes.Code.Rect.«initialize», RubyM.bind_run, var_run, bindO_ok]
  rw [ivarSet_run_of _ _ (cls := cls) (fs := []) rfl]
  simp only [bindO_ok]
  rw [ivarSet_run_of _ _ (cls := cls) (fs := [("@w", Env.lookup [(ctorKey, .obj cls []), ("w", .int w), ("h", .int h)] "w")]) rfl]
  simp only [bindO_ok]
  show (var ctorKey c _ : Outcome Value) = _
  rw [var_run]
  simp [Env.set, Env.lookup, List.lookup, ctorKey, rectVal]

/-- **`Rect.new(w, h)`**: `@w = w`・`@h = h` の `Rect`。 -/
theorem rect_new (k : Nat) (w h : Int) (c : Ctx) (st : St) :
    newObj (table ms (k + 2)) "Rect" [.int w, .int h] c st = (.ok (rectVal "Rect" w h), st) := by
  rw [newObj, show ctorName "Rect" = "Rect#initialize" from rfl]
  exact rect_init_run "Rect" (k + 1) w h c st

/-- **`Square.new(s)`**: initialize の `super(s, s)` が `Rect` の initialize を呼び、縦横が `s` の `Square` になる。 -/
theorem square_new (k : Nat) (s : Int) (c : Ctx) (st : St) :
    newObj (table ms (k + 2)) "Square" [.int s] c st = (.ok (rectVal "Square" s s), st) := by
  refine newObj_of_body { st with env := [(ctorKey, rectVal "Square" s s), ("s", .int s)] } (m := Shapes.Square.«initialize») (v := rectVal "Square" s s)
    (by with_unfolding_all rfl) rfl rfl ?_ (by simp [Env.lookup, ctorKey, List.lookup, rectVal]) rfl rfl
  rw [Shapes.Code.Square.«initialize_eq»]
  simp only [Shapes.Code.Square.«initialize», RubyM.bind_run, var_run, bindO_ok]
  have hp : Shapes.Square.«initialize».params = ["s"] := rfl
  simp only [hp, List.zip_cons_cons, List.zip_nil_left, Env.lookup, List.lookup, ctorKey, beq_self_eq_true,
    show ("s" == "%ctor") = false from rfl]
  rw [rect_init_run]
  simp [assign_run, Env.set]

/-- **`Frame.new(w, h, t)`**: `super(w, h)` で `@w`・`@h` を入れ、続けて `@t = t`。 -/
theorem frame_new (k : Nat) (w h t : Int) (c : Ctx) (st : St) :
    newObj (table ms (k + 2)) "Frame" [.int w, .int h, .int t] c st = (.ok (frameVal w h t), st) := by
  refine newObj_of_body { st with env := [(ctorKey, frameVal w h t), ("w", .int w), ("h", .int h), ("t", .int t)] }
    (m := Shapes.Frame.«initialize») (v := .int t) (by with_unfolding_all rfl) rfl rfl ?_
    (by simp [Env.lookup, ctorKey, List.lookup, frameVal]) rfl rfl
  rw [Shapes.Code.Frame.«initialize_eq»]
  simp only [Shapes.Code.Frame.«initialize», RubyM.bind_run, var_run, bindO_ok]
  have hp : Shapes.Frame.«initialize».params = ["w", "h", "t"] := rfl
  simp only [hp, List.zip_cons_cons, List.zip_nil_left, Env.lookup, List.lookup, ctorKey, beq_self_eq_true,
    show ("w" == "%ctor") = false from rfl, show ("h" == "%ctor") = false from rfl, show ("h" == "w") = false from rfl]
  rw [rect_init_run]
  simp only [assign_run, bindO_ok]
  rw [ivarSet_run_of _ _ (cls := "Frame") (fs := [("@h", .int h), ("@w", .int w)]) (by simp [Env.set, ctorKey, rectVal])]
  simp [Env.set, ctorKey, List.lookup, rectVal, frameVal]

/-- **`Rect#area`**: `w * h`。 -/
theorem rect_area (k : Nat) (w h : Int) (c : Ctx) (st : St) (hs : Small c.mode [w, h]) :
    table ms (k + 2) (methodKey "Rect" "area") [rectVal "Rect" w h] c st = (.ok (.int (w * h)), st) :=
  area_run (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl rfl
    (fits_of_small hs fun hx => by
      have := natAbs_mul_le (hx w (by simp)) (hx h (by simp)); omega)

/-- **`Square#area`**（`Rect` から受け継いだメソッド）: `s * s`。 -/
theorem square_area (k : Nat) (s : Int) (c : Ctx) (st : St) (hs : Small c.mode [s]) :
    table ms (k + 2) (methodKey "Square" "area") [rectVal "Square" s s] c st = (.ok (.int (s * s)), st) :=
  area_run (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl rfl
    (fits_of_small hs fun h => by
      have := natAbs_mul_le (h s (by simp)) (h s (by simp)); omega)

/-- **`Square#perimeter`**（`Rect` から受け継いだメソッド）: `4 * s`。 -/
theorem square_perimeter (k : Nat) (s : Int) (c : Ctx) (st : St) (hs : Small c.mode [s]) :
    table ms (k + 2) (methodKey "Square" "perimeter") [rectVal "Square" s s] c st = (.ok (.int (4 * s)), st) := by
  rw [show 4 * s = 2 * (s + s) by omega]
  exact perimeter_run (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl rfl
    (fits_of_small hs fun h => by have := h s (by simp); omega)
    (fits_of_small hs fun h => by have := h s (by simp); omega)

/-- **`Frame#perimeter`**（`Rect` から受け継いだメソッド）: 外側の周の長さ `2 * (w + h)`。 -/
theorem frame_perimeter (k : Nat) (w h t : Int) (c : Ctx) (st : St) (hs : Small c.mode [w, h]) :
    table ms (k + 2) (methodKey "Frame" "perimeter") [frameVal w h t] c st = (.ok (.int (2 * (w + h))), st) :=
  perimeter_run (by with_unfolding_all rfl) (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl rfl
    (fits_of_small hs fun h' => by have := h' w (by simp); have := h' h (by simp); omega)
    (fits_of_small hs fun h' => by have := h' w (by simp); have := h' h (by simp); omega)

/-- 額縁の面積の仕様: 外側の面積から内側（各辺から `t` ずつ削った長方形）の面積を引いたもの。 -/
def frameArea (w h t : Int) : Int := w * h - (w - 2 * t) * (h - 2 * t)

/-- 額縁の面積は、縁の幅 × 縁の中心線の長さ（`2 * (w + h - 2 * t)`）。 -/
theorem frameArea_eq (w h t : Int) : frameArea w h t = t * (2 * (w + h - 2 * t)) := by
  unfold frameArea; grind

/-- **`Frame#area`**（オーバーライドして `super` を呼ぶメソッド）: `super` が `Rect#area` の本体を `Frame` のオブジェクトで動かして
外側の面積 `w * h` を返し、そこから内側の面積を引く。 -/
theorem frame_area (k : Nat) (w h t : Int) (c : Ctx) (st : St) (hs : Small c.mode [w, h, t]) :
    table ms (k + 3) (methodKey "Frame" "area") [frameVal w h t] c st = (.ok (.int (frameArea w h t)), st) := by
  have hb : (∀ x ∈ [w, h, t], x.natAbs ≤ 2 ^ 29) → w.natAbs ≤ 2 ^ 29 ∧ h.natAbs ≤ 2 ^ 29 ∧ t.natAbs ≤ 2 ^ 29 :=
    fun h' => ⟨h' w (by simp), h' h (by simp), h' t (by simp)⟩
  have f1 : Fits c.mode (w * h) := fits_of_small hs fun h' => by
    obtain ⟨a, b, -⟩ := hb h'; have := natAbs_mul_le a b; omega
  have f2 : Fits c.mode (2 * t) := fits_of_small hs fun h' => by obtain ⟨-, -, a⟩ := hb h'; omega
  have f3 : Fits c.mode (w - 2 * t) := fits_of_small hs fun h' => by obtain ⟨a, -, b⟩ := hb h'; omega
  have f4 : Fits c.mode (h - 2 * t) := fits_of_small hs fun h' => by obtain ⟨-, a, b⟩ := hb h'; omega
  have f5 : Fits c.mode ((w - 2 * t) * (h - 2 * t)) := fits_of_small hs fun h' => by
    obtain ⟨a, b, d⟩ := hb h'
    have := natAbs_mul_le (A := 3 * 2 ^ 29) (B := 3 * 2 ^ 29) (a := w - 2 * t) (b := h - 2 * t) (by omega) (by omega); omega
  have f6 : Fits c.mode (frameArea w h t) := fits_of_small hs fun h' => by
    obtain ⟨a, b, d⟩ := hb h'
    have := natAbs_mul_le a b
    have := natAbs_mul_le (A := 3 * 2 ^ 29) (B := 3 * 2 ^ 29) (a := w - 2 * t) (b := h - 2 * t) (by omega) (by omega)
    unfold frameArea; omega
  obtain ⟨S, hS, hself⟩ := self_state "Frame" [("@t", .int t), ("@h", .int h), ("@w", .int w)] c st
  have hsup : table ms (k + 2) (methodKey "Rect" "area") [frameVal w h t] c S = (.ok (.int (w * h)), S) :=
    area_run (cls := "Frame") (st := S) (fs := [("@t", .int t), ("@h", .int h), ("@w", .int w)]) (by with_unfolding_all rfl)
      (by with_unfolding_all rfl) (by with_unfolding_all rfl) rfl rfl f1
  refine table_call_pure S (m := ClassMember.toMethod "Frame" (.defn Shapes.Frame.«area»)) (by with_unfolding_all rfl) rfl ?_
    (by rw [hS]) (by rw [hS]) (by with_unfolding_all rfl)
  have hS0 : ({ st with env := List.zip (ClassMember.toMethod "Frame" (.defn Shapes.Frame.«area»)).params [frameVal w h t] } : St) = S := by
    rw [hS]; rfl
  rw [hS0]
  show denote (table ms (k + 2)) Shapes.Frame.«area».body c S = _
  rw [Shapes.Code.Frame.«area_eq»]
  have hr : ∀ x, ms.find? (methodKey "Frame" x) = some (ClassMember.toMethod "Frame" (.reader x)) → (x = "initialize") = False → (x = "%alloc") = False →
      dispatch (table ms (k + 2)) (frameVal w h t) x [] c S = (.ok (Env.lookup [("@t", .int t), ("@h", .int h), ("@w", .int w)] ("@" ++ x)), S) :=
    fun x hx hi ha => dispatch_reader (k := k + 1) hi hx ha
  have h2 : Fits c.mode 2 := fits_of_le (by decide) (by decide)
  have lw : Env.lookup [("@t", .int t), ("@h", .int h), ("@w", .int w)] "@w" = .int w := rfl
  have lh : Env.lookup [("@t", .int t), ("@h", .int h), ("@w", .int w)] "@h" = .int h := rfl
  have lt : Env.lookup [("@t", .int t), ("@h", .int h), ("@w", .int w)] "@t" = .int t := rfl
  simp only [Shapes.Code.Frame.«area», RubyM.bind_run, hself, bindO_ok]
  rw [show (frameVal w h t) = .obj "Frame" [("@t", .int t), ("@h", .int h), ("@w", .int w)] from rfl] at hsup hr
  simp only [show methodKey "Rect" "area" = "Rect#area" from rfl] at hsup
  simp only [hsup, hself, bindO_ok, lit_run h2, hr "w" (by with_unfolding_all rfl) (by simp) (by simp), hr "h" (by with_unfolding_all rfl) (by simp) (by simp),
    hr "t" (by with_unfolding_all rfl) (by simp) (by simp), show ("@" ++ "w") = "@w" from rfl, show ("@" ++ "h") = "@h" from rfl,
    show ("@" ++ "t") = "@t" from rfl, lw, lh, lt, binop_int, evalBinOp_mul f2, evalBinOp_sub f3, evalBinOp_sub f4,
    evalBinOp_mul f5, liftE_ok]
  rw [show frameArea w h t = w * h - (w - 2 * t) * (h - 2 * t) from rfl] at f6 ⊢
  simp only [evalBinOp_sub f6, liftE_ok]

end SpinelSem.Specs.Shapes
