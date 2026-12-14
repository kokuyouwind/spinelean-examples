import SpinelSem.SpecSupport
import Proofs.Gen.TextTools
import SpinelSem.BuiltinLemmas
import SpinelSem.BlockBuiltinLemmas
import SpinelSem.StringLemmas

/-!
# lib/text_tools.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`TextTools.Code.<メソッド名>`）と、
それが評価器と一致すること（`TextTools.Code.<メソッド名>_eq`）は `Proofs/Gen/TextTools.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.TextTools

open SpinelSem SpinelSem.FromRuby

/-- **lib/text_tools.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel TextTools.program =
      { stdout := "true\nfalse\ntrue\n5\n0\nRKM\n\"\"\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 文字列を処理する

文字列は値（`.str s`）としてメソッドに渡り、ヒープには置かれない。`downcase`・`upcase` は ASCII の文字列だけが
意味論の対象なので、仕様は `isAscii s = true` を前提にする（ASCII でない文字列では、意味論は挙動を定めない）。

- `palindrome?(s)`: 小文字にした文字の列 `lower s` が、逆から読んでも同じか
- `count_vowels(s)`: `each_char` で1文字ずつ読み、母音（`isVowel`）の数を数える。不変条件は「前から `i` 文字の母音の数」
- `initials(s)`: `split` した単語の頭文字を大文字にしてつなぐ。`split` の単語は空でない（`strSplit_words`）ので `w[0]` は1文字
-/

/-- lib/text_tools.rb のメソッド表。 -/
def ms : Methods := [TextTools.«palindrome?», TextTools.«count_vowels», TextTools.«initials»]

/-- 小文字にした文字の列。 -/
def lower (s : String) : List Char := s.toList.map Char.toLower

/-- **`palindrome?(s)` の仕様**: ASCII の文字列 `s` について、小文字にした文字の列が逆から読んでも同じなら true を返す。
状態は変えない。 -/
theorem palindrome_call (s : String) (k : Nat) (c : Ctx) (st : St) (h : isAscii s = true) :
    table ms (k + 1) "palindrome?" [.str s] c st = (.ok (.bool (decide (lower s = (lower s).reverse))), st) := by
  refine table_call_pure { st with env := [("t", .str (String.ofList (lower s))), ("s", .str s)] }
    (m := TextTools.«palindrome?») rfl rfl ?_ rfl rfl
  rw [TextTools.Code.«palindrome?_eq»]
  have hp : TextTools.«palindrome?».params = ["s"] := rfl
  simp [TextTools.Code.«palindrome?», hp, rubym, var_run, assign_run, Env.set, Env.lookup_cons, dispatch_str,
    evalSend_downcase h, liftE, binop_str, strDeref, evalBinOp_eq_str, lower]
  congr 1
  apply propext
  constructor
  · intro he; simpa using congrArg String.toList he
  · intro he; exact congrArg String.ofList he

/-- 母音（a・e・i・o・u）か。 -/
def isVowel (ch : Char) : Bool := ch ∈ ['a', 'e', 'i', 'o', 'u']

/-- 文字の列の母音の数。 -/
def vowels (cs : List Char) : Nat := (cs.filter isVowel).length

/-- `"aeiou".include?(ch)`（`ch` は1文字の String）は、`ch` が母音か。 -/
theorem charsHas_vowel (ch : Char) : charsHas [ch] "aeiou".toList = isVowel ch := by
  have h := charsHas_iff [ch] "aeiou".toList
  have h2 : [ch] <:+: "aeiou".toList ↔ ch ∈ ['a', 'e', 'i', 'o', 'u'] := by
    show [ch] <:+: ['a', 'e', 'i', 'o', 'u'] ↔ _
    constructor
    · intro hi; exact hi.subset (List.mem_singleton_self ch)
    · intro hm
      obtain ⟨l, r, hl⟩ := List.mem_iff_append.1 hm
      exact ⟨l, r, by rw [hl]; simp⟩
  have h3 : charsHas [ch] "aeiou".toList = true ↔ isVowel ch = true := by
    rw [h, h2]; simp [isVowel]
  cases h4 : isVowel ch <;> cases h5 : charsHas [ch] "aeiou".toList <;> simp_all

theorem charsHas_vowel' (ch : Char) : charsHas [ch] ['a', 'e', 'i', 'o', 'u'] = isVowel ch := by
  have := charsHas_vowel ch
  simpa using this

theorem vowels_take_succ (cs : List Char) {i : Nat} (hi : i < cs.length) :
    vowels (cs.take (i + 1)) = vowels (cs.take i) + if isVowel cs[i] then 1 else 0 := by
  simp only [vowels]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.filter_append, List.length_append]
  cases h : isVowel cs[i] <;> simp [h]

theorem vowels_le (cs : List Char) : vowels cs ≤ cs.length := List.length_filter_le _ _

/-- **`count_vowels(s)` の仕様**: 文字列 `s` の母音の数を返し、状態を変えない。
Spinel モードでは文字数が int64 に収まること。繰り返しの上限は文字数より大きいこと。 -/
theorem count_vowels_call (s : String) (k : Nat) (c : Ctx) (st : St)
    (hlen : Fits c.mode s.length) (hfuel : s.length < c.fuel) :
    table ms (k + 1) "count_vowels" [.str s] c st = (.ok (.int (vowels s.toList)), st) := by
  have hf : ∀ z : Int, 0 ≤ z → z ≤ s.length → Fits c.mode z := by
    intro z h0 h1
    rcases hlen with h | ⟨_, h⟩
    · exact .inl h
    · exact .inr ⟨by unfold int64Min; omega, by omega⟩
  have hc0 : Fits c.mode 0 := hf 0 (by omega) (by omega)
  have hsl : (strChars s).length = s.length := strChars_length s
  have hsl' : s.toList.length = s.length := by simp [String.length]
  let T : Nat → St := fun i => { st with env := [("n", .int (vowels (s.toList.take i))), ("s", .str s)] }
  let blk : List Value → St → Outcome Value := fun ws s' =>
    (blockM ["ch"] ["ch"] (do
      if (← dispatch (table ms k) (← strLit "aeiou") "include?" [← var "ch"]).truthy then
        assign "n" (← binop .add (← var "n") (← lit 1))
      else
        pure .nil)).run ws c s'
  have hstep : ∀ i (h : i < (strChars s).length) (s' : St), s' = T i → ∃ v s'',
      blk [.str ((strChars s)[i]'h)] s' = (.ok v, s'') ∧ s'' = T (i + 1) := by
    intro i hi s' hs
    subst hs
    have hi' : i < s.toList.length := by omega
    have hch : (strChars s)[i]'hi = String.singleton s.toList[i] := by simp [strChars]
    have hv := vowels_take_succ s.toList hi'
    have hle := vowels_le (s.toList.take (i + 1))
    have hlt : (s.toList.take (i + 1)).length ≤ s.length := by simp; omega
    simp only [blk, blockM, Block.run, blockO, hch]
    cases hvw : isVowel s.toList[i]
    · refine ⟨.nil, T (i + 1), ?_, rfl⟩
      simp [List.lookup, T, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, strLit_run (by decide : isAscii "aeiou" = true),
        dispatch_str, liftE, charsHas_vowel', hvw, hv]
    · have hfit : Fits c.mode ((vowels (s.toList.take i) : Int) + 1) := hf _ (by omega) (by rw [hv, hvw] at hle; simp at hle; omega)
      refine ⟨.int ((vowels (s.toList.take i) : Int) + 1), T (i + 1), ?_, rfl⟩
      simp [List.lookup, T, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, strLit_run (by decide : isAscii "aeiou" = true),
        dispatch_str, liftE, charsHas_vowel', hvw, hv, evalBinOp_add hfit, lit_run (hf 1 (by omega) (by omega))]
  have hE : sendBlock (table ms k) (.str s) "each_char" []
      (blockM ["ch"] ["ch"] (do
        if (← dispatch (table ms k) (← strLit "aeiou") "include?" [← var "ch"]).truthy then
          assign "n" (← binop .add (← var "n") (← lit 1))
        else
          pure .nil)) c (T 0) = (.ok (.str s), T s.length) := by
    obtain ⟨s', h, hs'⟩ := each_char_inv (blk := blk) (s := s) (bound := c.fuel) (st := T 0) (mode := c.mode)
      (fun i s' => s' = T i) hstep (by omega) rfl
    rw [sendBlock_str, ← hsl, ← hs']; exact h
  refine table_call_pure (m := TextTools.«count_vowels») (T s.length) rfl rfl ?_ rfl rfl
  rw [TextTools.Code.«count_vowels_eq»]
  have hp : TextTools.«count_vowels».params = ["s"] := rfl
  simp only [TextTools.Code.«count_vowels», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  have hs0 : ({ st with env := Env.set (["s"].zip [Value.str s]) "n" (.int 0) } : St) = T 0 := by
    simp [T, Env.set, vowels]
  have hv : var "s" c (T 0) = (.ok (.str s), T 0) := by simp [var_run, T, Env.lookup_cons]
  rw [hs0, hv, bindO_ok, hE, bindO_ok]
  simp [var_run, T, Env.lookup_cons, ← hsl']

/-- `split` が分けた単語の文字は、どれも元の文字列にある。 -/
theorem splitWs_mem : ∀ (cur cs : List Char), ∀ w ∈ splitWs cur cs, ∀ x ∈ w, x ∈ cur ∨ x ∈ cs
  | cur, [] => by
    intro w hw x hx
    simp only [splitWs] at hw
    split at hw
    · simp at hw
    · simp only [List.mem_singleton] at hw; subst hw; exact .inl (List.mem_reverse.1 hx)
  | cur, c :: cs => by
    intro w hw x hx
    simp only [splitWs] at hw
    split at hw
    · split at hw
      · rcases splitWs_mem [] cs w hw x hx with h | h
        · simp at h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact .inl (List.mem_reverse.1 hx)
        · rcases splitWs_mem [] cs w hw x hx with h | h
          · simp at h
          · exact .inr (List.mem_cons_of_mem _ h)
    · rcases splitWs_mem (c :: cur) cs w hw x hx with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (List.mem_cons_self ..)
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

/-- 単語の頭文字（大文字にしたもの）。`split` の単語は空でないので、`'a'` は使われない。 -/
def initial (w : String) : String := String.ofList [(w.toList.headD 'a').toUpper]

/-- 単語の列の頭文字をつないだもの。 -/
def initialsOf (ws : List String) : String := String.join (ws.map initial)

theorem initialsOf_take_succ (ws : List String) {i : Nat} (hi : i < ws.length) :
    initialsOf (ws.take (i + 1)) = initialsOf (ws.take i) ++ initial ws[i] := by
  simp only [initialsOf]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, String.join_append]
  simp

/-- **`initials(s)` の仕様**: ASCII の文字列 `s` について、単語（`s.split`）の頭文字を大文字にしてつないだ文字列を返す。
ヒープの末尾には `split` が作った単語の配列が足される。出力とほかのヒープは変えない。繰り返しの上限は単語の数より大きいこと。 -/
theorem initials_call (s : String) (k : Nat) (c : Ctx) (st : St) (h : isAscii s = true)
    (hfuel : (strSplit s none).length < c.fuel) :
    table ms (k + 1) "initials" [.str s] c st =
      (.ok (.str (initialsOf (strSplit s none))), { st with heap := st.heap ++ [.arr ((strSplit s none).map .str)] }) := by
  let ws := strSplit s none
  let H := st.heap.length
  let T : Nat → St := fun i => St.mk [("r", Value.str (initialsOf (ws.take i))), ("s", Value.str s)] st.out
    (st.heap ++ [.arr (ws.map .str)]) st.frames
  let blk : List Value → St → Outcome Value := fun vs s' =>
    (blockM ["w"] ["w"] (do
      assign "r" (← binop .add (← var "r") (← dispatch (table ms k) (← dispatch (table ms k) (← var "w") "[]" [← lit 0]) "upcase" [])))).run vs c s'
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hstep : ∀ i (hi : i < (ws.map Value.str).length) (s' : St), s' = T i → ∃ v s'',
      blk [(ws.map Value.str)[i]] s' = (.ok v, s'') ∧ s'' = T (i + 1) := by
    intro i hi s' hs
    subst hs
    simp only [List.length_map] at hi
    have hw : ws[i] ∈ strSplit s none := List.getElem_mem hi
    obtain ⟨hne, _⟩ := strSplit_words s _ hw
    obtain ⟨ch, cs, hcs⟩ : ∃ ch cs, ws[i].toList = ch :: cs := by
      cases hh : ws[i].toList with
      | nil => exact absurd (String.toList_eq_nil_iff.1 hh) hne
      | cons ch cs => exact ⟨ch, cs, rfl⟩
    have hasc : isAscii (String.singleton ch) = true := by
      have hmem : ch ∈ s.toList := by
        simp only [strSplit, List.mem_map] at hw
        obtain ⟨l, hl, hle⟩ := hw
        have : ch ∈ l := by
          have := congrArg String.toList hle
          simp only [String.toList_ofList] at this
          rw [this, hcs]; exact List.mem_cons_self ..
        rcases splitWs_mem [] s.toList l hl ch this with h' | h'
        · simp at h'
        · exact h'
      simp [isAscii] at h ⊢
      exact h ch hmem
    refine ⟨.str (initialsOf (ws.take (i + 1))), T (i + 1), ?_, rfl⟩
    simp only [blk, blockM, Block.run, blockO]
    simp [List.lookup, T, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, lit_run hc0,
      strIndex, hcs, dispatch_str, liftE, evalSend_upcase hasc, binop_str, strDeref, evalBinOp_concat,
      initialsOf_take_succ ws hi, initial]
  have harr : ∀ i, arrGet (T i).heap H = some (ws.map .str) := by
    intro i; simp [T, H, arrGet]
  have hE : sendBlock (table ms k) (.ref "Array" H) "each" []
      (blockM ["w"] ["w"] (do
        assign "r" (← binop .add (← var "r") (← dispatch (table ms k) (← dispatch (table ms k) (← var "w") "[]" [← lit 0]) "upcase" [])))) c (T 0) =
      (.ok (.ref "Array" H), T ws.length) := by
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ws.map .str) (bound := c.fuel) (st := T 0) (fun i s => s = T i)
      (fun i s hs => by subst hs; exact harr i) hstep (by simpa using hfuel) rfl
    simp only [List.length_map] at hs'
    rw [sendBlock_array, ← hs']; exact h
  have hbody : denote (table ms k) TextTools.«initials».body c { st with env := TextTools.«initials».params.zip [.str s] } =
      (.ok (.str (initialsOf ws)), T ws.length) := by
    rw [TextTools.Code.«initials_eq»]
    have hp : TextTools.«initials».params = ["s"] := rfl
    simp only [TextTools.Code.«initials», hp, RubyM.bind_run, bindO_ok, strLit_run (by decide : isAscii "" = true), assign_run,
      var_run, Env.set, List.zip_cons_cons, List.zip_nil_left, Env.lookup_cons, bindO_ok]
    simp only [show ("s" = "r") = False by decide, ite_false, List.filter_cons, List.filter_nil,
      show ("s" != "r") = true by decide, ite_true, Env.lookup_cons, dispatch_split, allocO, bindO_ok]
    have hs0 : St.mk [("r", Value.str ""), ("s", Value.str s)] st.out
        (st.heap ++ [HeapObj.arr (List.map Value.str (strSplit s none))]) st.frames = T 0 := by
      simp [T, ws, initialsOf]
    rw [hs0, hE, bindO_ok]
    simp [T, Env.lookup_cons, List.take_length]
  rw [table_call (by rfl) rfl hbody]

end SpinelSem.Specs.TextTools
