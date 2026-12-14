import SpinelSem.SpecSupport
import Proofs.Gen.WordCount
import SpinelSem.HashLemmas
import SpinelSem.BuiltinLemmas

/-!
# lib/word_count.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`WordCount.Code.<メソッド名>`）と、
それが評価器と一致すること（`WordCount.Code.<メソッド名>_eq`）は `Proofs/Gen/WordCount.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.WordCount

open SpinelSem SpinelSem.FromRuby

/-- **lib/word_count.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel WordCount.program =
      { stdout := "{\"the\" => 3, \"cat\" => 1, \"and\" => 2, \"hat\" => 1, \"bat\" => 1}\n3\n0\nthe\n{}\nnil\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 文字列を区切って Hash で数える

`word_count(s)` は `s.split`（空白で区切った単語の列。意味論では `strSplit s none`）を前から読み、
Hash の `counts[w] += 1` で回数を数える。仕様は Lean の関数 `wordTally`（単語と回数の組の列。キーは最初に出てきた順）で書く。

Hash はヒープに置かれるので、`word_count` の仕様は「呼んだあとのヒープの末尾に、組が `wordTally` の Hash と、
`split` が作った配列が足される」という形になる（`Hash.new(0)` が先なので Hash の番地は `st.heap.length`）。
`wordTally_count` は「単語 `w` の回数は、単語の列での `w` の出現回数」を言う。
-/

/-- 表 `ps`（単語と回数）に単語 `w` を1つ数える: あれば回数を1増やし（位置は変えない）、なければ末尾に回数 1 で足す。 -/
def bump (ps : List (String × Int)) (w : String) : List (String × Int) :=
  match ps.lookup w with
  | some n => ps.map (fun p => if p.1 = w then (w, n + 1) else p)
  | none => ps ++ [(w, 1)]

/-- 単語の列 `ws` の、単語ごとの回数の表（キーは最初に出てきた順）。 -/
def wordTally (ws : List String) : List (String × Int) := ws.foldl bump []

/-- 表の単語 `w` の回数（なければ 0。Ruby の `Hash.new(0)` の既定値と同じ）。 -/
def cnt (ps : List (String × Int)) (w : String) : Int := (ps.lookup w).getD 0

/-- 単語と回数の組の列を、Hash の組にする。 -/
def strEntries (ps : List (String × Int)) : List (Value × Value) := ps.map (fun p => (.str p.1, .int p.2))

theorem lookup_strEntries (ps : List (String × Int)) (w : String) :
    (strEntries ps).lookup (.str w) = (ps.lookup w).map .int := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨y, v⟩ := p
    by_cases h : w = y
    · subst h; simp [strEntries, List.lookup]
    · have h' : (Value.str w == Value.str y) = false := by simp [h]
      have h'' : (w == y) = false := by simp [h]
      simp only [strEntries, List.map_cons, List.lookup, h', h''] at ih ⊢
      exact ih

theorem lookup_map_bump (ps : List (String × Int)) (x w : String) (n : Int) :
    (ps.map (fun p => if p.1 = x then (x, n + 1) else p)).lookup w =
      if w = x then (ps.lookup w).map (fun _ => n + 1) else ps.lookup w := by
  induction ps with
  | nil => by_cases h : w = x <;> simp [h, List.lookup]
  | cons p ps ih =>
    obtain ⟨y, v⟩ := p
    by_cases hyx : y = x
    · subst hyx
      by_cases hw : w = y
      · subst hw; simp [List.lookup]
      · have : (w == y) = false := by simp [hw]
        simp only [List.map_cons, ite_true, List.lookup, this]
        simpa [hw] using ih
    · by_cases hw : w = y
      · subst hw; simp [List.lookup, hyx]
      · have : (w == y) = false := by simp [hw]
        simp only [List.map_cons, hyx, ite_false, List.lookup, this]
        exact ih

/-- 1つ数えると、その単語の回数だけが1増える。 -/
theorem cnt_bump (ps : List (String × Int)) (x w : String) :
    cnt (bump ps x) w = cnt ps w + if w = x then 1 else 0 := by
  unfold bump cnt
  cases h : ps.lookup x with
  | some n =>
    simp only
    rw [lookup_map_bump]
    by_cases hw : w = x
    · subst hw; simp [h]
    · simp [hw]
  | none =>
    simp only [List.lookup_append]
    by_cases hw : w = x
    · subst hw; simp [h, List.lookup]
    · have : (w == x) = false := by simp [hw]
      cases ps.lookup w <;> simp [List.lookup, this, hw]

/-- **数えた表の性質**: 単語 `w` の回数は、単語の列 `ws` での `w` の出現回数。 -/
theorem wordTally_count (ws : List String) (w : String) : cnt (wordTally ws) w = ws.count w := by
  suffices ∀ ps, cnt (ws.foldl bump ps) w = cnt ps w + ws.count w by
    simpa [wordTally, cnt] using this []
  induction ws with
  | nil => intro ps; simp
  | cons x ws ih =>
    intro ps
    simp only [List.foldl_cons, ih, cnt_bump, List.count_cons]
    by_cases hw : w = x
    · subst hw; simp; omega
    · have : (x == w) = false := by simp [Ne.symm hw]
      simp [hw, this]

theorem wordTally_take_succ (ws : List String) {i : Nat} (hi : i < ws.length) :
    wordTally (ws.take (i + 1)) = bump (wordTally (ws.take i)) ws[i] := by
  simp only [wordTally]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

/-- Hash の `counts[w] = counts[w] + 1` は、表の `bump`。 -/
theorem hashInsert_bump (ps : List (String × Int)) (x : String) :
    hashInsert (strEntries ps) (.str x) (.int (cnt ps x + 1)) = strEntries (bump ps x) := by
  rw [hashInsert_of_agrees (keyAgrees_rigid _ (by simp))]
  unfold bump cnt
  rw [lookup_strEntries]
  cases h : ps.lookup x with
  | some n =>
    simp only [Option.map_some, Option.isSome_some, ite_true, Option.getD_some, strEntries, List.map_map]
    apply List.map_congr_left
    intro p _
    by_cases hp : p.1 = x <;> simp [hp]
  | none => simp [strEntries]

theorem lookup_strEntries_getD (ps : List (String × Int)) (w : String) :
    ((strEntries ps).lookup (.str w)).getD (.int 0) = .int (cnt ps w) := by
  rw [lookup_strEntries]; unfold cnt; cases ps.lookup w <;> rfl

theorem hashGet_last (H : Heap) (es : List (Value × Value)) (d : Value) (n : Nat) :
    hashGet (H ++ [.hash es d n]) H.length = some (es, d, n) := by
  simp [hashGet]

/-- lib/word_count.rb のメソッド表。 -/
def ms : Methods := [WordCount.«word_count», WordCount.«most_frequent»]

/-- **`word_count(s)` の仕様**: 文字列 `s` の単語（`s.split`）を数えた Hash を新しく作って返す。組は `wordTally`
（最初に出てきた順の単語と回数）、既定値は 0。ヒープの末尾には、その Hash と `split` が作った単語の配列が足される。
出力とほかのヒープは変えない。Spinel モードでは単語の数が int64 に収まること。繰り返しの上限は単語の数より大きいこと。 -/
theorem word_count_call (s : String) (k : Nat) (c : Ctx) (st : St)
    (hm : c.mode = .cruby ∨ (strSplit s none).length < 9223372036854775807)
    (hfuel : (strSplit s none).length < c.fuel) :
    table ms (k + 1) "word_count" [.str s] c st =
      (.ok (.ref "Hash" st.heap.length),
        { st with heap := st.heap ++ [.hash (strEntries (wordTally (strSplit s none))) (.int 0) 0,
                                      .arr ((strSplit s none).map .str)] }) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c.mode 1 := fits_of_le (by decide) (by decide)
  let ws := strSplit s none
  let H := st.heap.length
  let A : HeapObj := .arr (ws.map .str)
  let S : Nat → St := fun i =>
    { env := [("counts", .ref "Hash" H), ("s", .str s)], out := st.out,
      heap := st.heap ++ [.hash (strEntries (wordTally (ws.take i))) (.int 0) 0, A], frames := st.frames }
  let blk : List Value → St → Outcome Value := fun vs s =>
    (blockM ["w"] ["w"] (do
      dispatch (table ms k) (← var "counts") "[]=" [← var "w",
        ← binop .add (← dispatch (table ms k) (← var "counts") "[]" [← var "w"]) (← lit 1)])).run vs c s
  have hstep : ∀ i (hi : i < (ws.map Value.str).length) (s : St), s = S i → ∃ v s',
      blk [(ws.map Value.str)[i]] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    simp only [List.length_map] at hi
    have hle : cnt (wordTally (ws.take i)) ws[i] ≤ i := by
      rw [wordTally_count]
      have := List.count_le_length (a := ws[i]) (l := ws.take i)
      have h2 : (ws.take i).length = i := by simp; omega
      omega
    have hge : 0 ≤ cnt (wordTally (ws.take i)) ws[i] := by rw [wordTally_count]; omega
    have hfit : Fits c.mode (cnt (wordTally (ws.take i)) ws[i] + 1) := by
      apply fits_of_or
      rcases hm with h | h
      · exact .inl h
      · right
        have hwl : ws.length = (strSplit s none).length := rfl
        omega
    refine ⟨.int (cnt (wordTally (ws.take i)) ws[i] + 1), S (i + 1), ?_, rfl⟩
    have hgS : hashGet (S i).heap H = some (strEntries (wordTally (ws.take i)), .int 0, 0) := by
      simp [S, H, hashGet]
    simp only [blk, blockM, Block.run, blockO]
    simp [List.lookup, S, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons, dispatch_hash,
      hashSendO, hashGet, lookup_strEntries_getD, evalBinOp_add hfit, lit_run hc1, hashInsert_bump,
      St.setHeap, H, wordTally_take_succ ws hi]
  have harr : ∀ i, arrGet (S i).heap (H + 1) = some (ws.map .str) := by
    intro i; simp [S, A, H, arrGet]
  have hE : sendBlock (table ms k) (.ref "Array" (H + 1)) "each" []
      (blockM ["w"] ["w"] (do
        dispatch (table ms k) (← var "counts") "[]=" [← var "w",
          ← binop .add (← dispatch (table ms k) (← var "counts") "[]" [← var "w"]) (← lit 1)])) c (S 0) =
      (.ok (.ref "Array" (H + 1)), S ws.length) := by
    obtain ⟨s', h, hs'⟩ := each_arr_inv (blk := blk) (ys := ws.map .str) (bound := c.fuel) (st := S 0) (fun i s => s = S i)
      (fun i s hs => by subst hs; exact harr i) hstep (by simpa using hfuel) rfl
    simp only [List.length_map] at hs'
    rw [sendBlock_array, ← hs']; exact h
  have hbody : denote (table ms k) WordCount.«word_count».body c { st with env := WordCount.«word_count».params.zip [.str s] } =
      (.ok (.ref "Hash" H), S ws.length) := by
    rw [WordCount.Code.«word_count_eq»]
    have hp : WordCount.«word_count».params = ["s"] := rfl
    simp only [WordCount.Code.«word_count», hp, RubyM.bind_run, bindO_ok, lit_run hc0, hashLit_run, assign_run]
    simp only [var_run, Env.set, List.zip_cons_cons, List.zip_nil_left, Env.lookup_cons, bindO_ok]
    simp only [show ("s" = "counts") = False by decide, ite_false, List.filter_cons, List.filter_nil,
      show ("s" != "counts") = true by decide, ite_true, Env.lookup_cons, dispatch_split, allocO, bindO_ok]
    have hs0 : St.mk [("counts", Value.ref "Hash" (List.length st.heap)), ("s", Value.str s)] st.out
          (st.heap ++ [HeapObj.hash [] (Value.int 0) 0] ++ [HeapObj.arr (List.map Value.str (strSplit s none))])
          st.frames = S 0 := by
      simp [S, H, A, ws, wordTally, strEntries]
    have hl : List.length (st.heap ++ [HeapObj.hash [] (Value.int 0) 0]) = H + 1 := by simp [H]
    rw [hs0, hl, hE, bindO_ok]
    simp [S, Env.lookup_cons]
  rw [table_call (by rfl) rfl hbody]
  simp [S, H, A, List.take_length, ws]

/-!
### いちばん多く出てきた単語

`most_frequent(counts)` は Hash を `each` で前から読み、回数がそれまでの最大より大きいときだけ単語を取り替える。
仕様は Lean の `foldl`（`mostFrequent`）で書く。`mostFrequent_max` は「返す単語の回数は、どの単語の回数以上」を言う。
-/

/-- 1組読んだあとの（いちばん多い単語, その回数）。回数が大きいときだけ取り替える（同じなら先のまま）。 -/
def pick (acc : Option String × Int) (p : String × Int) : Option String × Int :=
  if p.2 > acc.2 then (some p.1, p.2) else acc

/-- いちばん多く出てきた単語と、その回数（はじめは (なし, 0)）。 -/
def best (ps : List (String × Int)) : Option String × Int := ps.foldl pick (none, 0)

/-- Ruby の値にする（なしは nil）。 -/
def optStr : Option String → Value
  | none => .nil
  | some w => .str w

theorem foldl_pick (ps : List (String × Int)) (acc : Option String × Int) :
    acc.2 ≤ (ps.foldl pick acc).2 ∧ (∀ p ∈ ps, p.2 ≤ (ps.foldl pick acc).2) ∧
      (ps.foldl pick acc = acc ∨ ∃ w, (ps.foldl pick acc).1 = some w ∧ (w, (ps.foldl pick acc).2) ∈ ps) := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h1, h2, h3⟩ := ih (pick acc p)
    simp only [List.foldl_cons]
    have hp : acc.2 ≤ (pick acc p).2 ∧ p.2 ≤ (pick acc p).2 := by
      unfold pick; split <;> simp_all <;> omega
    refine ⟨by omega, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · omega
      · exact h2 q hq
    · rcases h3 with h3 | ⟨w, hw, hm⟩
      · rw [h3]
        unfold pick
        split
        · right; exact ⟨p.1, rfl, by simp⟩
        · left; rfl
      · right; exact ⟨w, hw, List.mem_cons_of_mem _ hm⟩

/-- **いちばん多い単語の性質**: 回数がすべて 0 以上の表で、`best ps` が単語 `w` と回数 `n` なら、`(w, n)` は表にあり、
どの単語の回数も `n` 以下。単語がない（なし）なら、表のどの回数も 0 以下（つまり空か、回数がみな 0）。 -/
theorem best_max (ps : List (String × Int)) :
    (∀ p ∈ ps, p.2 ≤ (best ps).2) ∧
      ((best ps).1 = none → ∀ p ∈ ps, p.2 ≤ 0) ∧
      (∀ w, (best ps).1 = some w → (w, (best ps).2) ∈ ps) := by
  obtain ⟨_, h2, h3⟩ := foldl_pick ps (none, 0)
  refine ⟨h2, ?_, ?_⟩
  · intro hn p hp
    rcases h3 with h3 | ⟨w, hw, _⟩
    · have := h2 p hp; simp only [h3] at this; exact this
    · simp [best, hw] at hn
  · intro w hw
    rcases h3 with h3 | ⟨w', hw', hm⟩
    · simp [best, h3] at hw
    · simp only [best] at hw ⊢; rw [hw] at hw'; cases hw'; exact hm

theorem best_take_succ (ps : List (String × Int)) {i : Nat} (hi : i < ps.length) :
    best (ps.take (i + 1)) = pick (best (ps.take i)) ps[i] := by
  simp only [best]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
  rfl

@[simp] theorem strEntries_length (ps : List (String × Int)) : (strEntries ps).length = ps.length := by simp [strEntries]

theorem strEntries_getElem (ps : List (String × Int)) {i : Nat} (hi : i < (strEntries ps).length) :
    (strEntries ps)[i] = (.str (ps[i]'(by simpa using hi)).1, .int (ps[i]'(by simpa using hi)).2) := by
  simp [strEntries]

theorem hashGet_iterSet {st : St} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat} (f : Nat → Nat)
    (ha : st.heap[a]? = some (.hash es d n)) : hashGet (hashIterSet f a st).heap a = some (es, d, f n) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.1 ha
  simp [hashIterSet, heq, St.setHeap, hashGet, hlt]

/-- **`most_frequent(counts)` の仕様**: 番地 `a` の Hash の組が単語と回数（`strEntries ps`）なら、`best ps` の単語
（なければ nil）を返し、状態を変えない（`each` の数も元に戻る）。繰り返しの上限は組の数より大きいこと。 -/
theorem most_frequent_call (a k : Nat) (ps : List (String × Int)) (d : Value) (m : Nat) (c : Ctx) (st : St)
    (ha : st.heap[a]? = some (.hash (strEntries ps) d m)) (hfuel : ps.length < c.fuel) :
    table ms (k + 1) "most_frequent" [.ref "Hash" a] c st = (.ok (optStr (best ps).1), st) := by
  have hc0 : Fits c.mode 0 := fits_of_le (by decide) (by decide)
  let T : Nat → St := fun i => { st with env := [("best_n", .int (best (ps.take i)).2), ("best", optStr (best (ps.take i)).1),
    ("counts", .ref "Hash" a)] }
  let S : Nat → St := fun i => hashIterSet (· + 1) a (T i)
  have hTa : ∀ i, (T i).heap[a]? = some (.hash (strEntries ps) d m) := fun _ => ha
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM ["w", "n"] ["w", "n"] (do
      if (← binop .gt (← var "n") (← var "best_n")).truthy then
        let _ ← assign "best" (← var "w")
        assign "best_n" (← var "n")
      else
        pure .nil)).run ws c s
  have hstep : ∀ i (hi : i < (strEntries ps).length) (s : St), s = S i → ∃ v s',
      blk [(strEntries ps)[i].1, (strEntries ps)[i].2] s = (.ok v, s') ∧ s' = S (i + 1) := by
    intro i hi s hs
    subst hs
    simp only [strEntries_length] at hi
    simp only [blk, blockM, Block.run, blockO, strEntries_getElem]
    by_cases hgt : ps[i].2 > (best (ps.take i)).2
    · refine ⟨.int ps[i].2, S (i + 1), ?_, rfl⟩
      simp [List.lookup, S, T, hashIterSet, ha, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_gt, hgt, St.setHeap, best_take_succ ps hi, pick, optStr]
    · refine ⟨.nil, S (i + 1), ?_, rfl⟩
      simp [List.lookup, S, T, hashIterSet, ha, bindParams, restoreVars, Env.set, rubym, Env.lookup_cons,
        evalBinOp_gt, hgt, St.setHeap, best_take_succ ps hi, pick]
  have hE : sendBlock (table ms k) (.ref "Hash" a) "each" []
      (blockM ["w", "n"] ["w", "n"] (do
        if (← binop .gt (← var "n") (← var "best_n")).truthy then
          let _ ← assign "best" (← var "w")
          assign "best_n" (← var "n")
        else
          pure .nil)) c (T 0) =
      (.ok (.ref "Hash" a), T ps.length) := by
    obtain ⟨s', h, hs'⟩ := each_hash_inv (blk := blk) (es := strEntries ps) (bound := c.fuel) (st := T 0)
      (fun i s => s = S i) (hashGet_of_eq ha) (fun i s hs => by subst hs; exact hashGet_iterSet _ (hTa i))
      hstep (by simpa using hfuel) rfl
    simp only [strEntries_length] at hs'
    rw [sendBlock_hash, h, hs']
    simp only [S]
    rw [hashIterSet_back (hTa _)]
  refine table_call_pure (m := WordCount.«most_frequent») (T ps.length) rfl rfl ?_ rfl rfl
  rw [WordCount.Code.«most_frequent_eq»]
  have hp : WordCount.«most_frequent».params = ["counts"] := rfl
  simp only [WordCount.Code.«most_frequent», hp, RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
  have hs0 : ({ st with env := Env.set (Env.set (["counts"].zip [Value.ref "Hash" a]) "best" .nil) "best_n" (.int 0) } : St) = T 0 := by
    simp [T, Env.set, best, optStr]
  have hv : var "counts" c (T 0) = (.ok (.ref "Hash" a), T 0) := by simp [var_run, T, Env.lookup_cons]
  rw [hs0, hv, bindO_ok, hE, bindO_ok]
  simp [var_run, T, Env.lookup_cons, List.take_length]

/-!
### 2つを合わせる

`most_frequent(word_count(s))` は、`s` の単語のうち出現回数がいちばん多いもの（同じなら先に出てきたもの）を返す。
Ruby の呼び出しの仕様（`word_count_call` と `most_frequent_call`）をつなぐと結果は `optStr (best (wordTally ws)).1`
になり、それが単語の列 `ws` についてどういう値かを `best_wordTally` が言う。
-/

theorem lookup_mem {ps : List (String × Int)} {x : String} {n : Int} (h : ps.lookup x = some n) : (x, n) ∈ ps := by
  induction ps with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
    obtain ⟨y, v⟩ := p
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup] at h; simp [h]
    · have : (x == y) = false := by simp [hxy]
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_of_mem {ps : List (String × Int)} (hnd : (ps.map (·.1)).Nodup) {x : String} {n : Int}
    (h : (x, n) ∈ ps) : ps.lookup x = some n := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨y, v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [List.lookup]
    · have hxy : x ≠ y := fun he => hnd.1 (he ▸ List.mem_map_of_mem (f := (·.1)) h)
      have : (x == y) = false := by simp [hxy]
      simp only [List.lookup, this]
      exact ih hnd.2 h

theorem lookup_none_not_mem {ps : List (String × Int)} {x : String} (h : ps.lookup x = none) : x ∉ ps.map (·.1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨y, v⟩ := p
    by_cases hxy : x = y
    · subst hxy; simp [List.lookup] at h
    · have : (x == y) = false := by simp [hxy]
      simp only [List.lookup, this] at h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hxy, ih h⟩

/-- 数えた表のキーは重ならず、どれも単語の列にある。 -/
theorem wordTally_keys (ws : List String) :
    ((wordTally ws).map (·.1)).Nodup ∧ ∀ p ∈ wordTally ws, p.1 ∈ ws := by
  suffices ∀ ps : List (String × Int), (ps.map (·.1)).Nodup → (∀ p ∈ ps, p.1 ∈ ws) → ∀ us : List String, (∀ u ∈ us, u ∈ ws) →
      ((us.foldl bump ps).map (·.1)).Nodup ∧ ∀ p ∈ us.foldl bump ps, p.1 ∈ ws by
    exact this [] (by simp) (by simp) ws (fun _ h => h)
  intro ps hnd hin us
  induction us generalizing ps with
  | nil => intro _; exact ⟨hnd, hin⟩
  | cons u us ih =>
    intro hu
    simp only [List.foldl_cons]
    apply ih _ ?_ ?_ (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    · unfold bump
      cases h : ps.lookup u with
      | some n =>
        simp only
        rw [List.map_map]
        have : ((·.1) ∘ fun p : String × Int => if p.1 = u then (u, n + 1) else p) = (·.1) := by
          funext p; by_cases hp : p.1 = u <;> simp [hp]
        rw [this]; exact hnd
      | none =>
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hnd, by simp, ?_⟩
        intro a ha b hb
        simp at hb
        subst hb
        intro he; subst he
        exact lookup_none_not_mem h ha
    · unfold bump
      cases h : ps.lookup u with
      | some n =>
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        by_cases hqu : q.1 = u
        · simp only [hqu, ite_true]; exact hu u (by simp)
        · simp only [hqu, ite_false]; exact hin q hq
      | none =>
        intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hin p hp
        · simp at hp; subst hp; exact hu u (by simp)

theorem wordTally_length_le (ws : List String) : (wordTally ws).length ≤ ws.length := by
  suffices ∀ ps : List (String × Int), (ws.foldl bump ps).length ≤ ps.length + ws.length by simpa [wordTally] using this []
  induction ws with
  | nil => intro ps; simp
  | cons x xs ih =>
    intro ps
    have h1 : (bump ps x).length ≤ ps.length + 1 := by unfold bump; cases ps.lookup x <;> simp
    have := ih (bump ps x)
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- **いちばん多い単語**: 単語の列 `ws` を数えた表で `best` が単語 `w` を選ぶなら、`w` は `ws` にあり、どの単語の
出現回数も `w` の出現回数以下。選ばない（nil）のは `ws` が空のときだけ。 -/
theorem best_wordTally (ws : List String) :
    (∀ w, (best (wordTally ws)).1 = some w → w ∈ ws ∧ ∀ v, ws.count v ≤ ws.count w) ∧
      ((best (wordTally ws)).1 = none → ws = []) := by
  obtain ⟨hnd, hin⟩ := wordTally_keys ws
  obtain ⟨hmax, hnone, hsome⟩ := best_max (wordTally ws)
  -- 列にある単語 v は、表に (v, 出現回数) としてある
  have hentry : ∀ v ∈ ws, (v, (ws.count v : Int)) ∈ wordTally ws := by
    intro v hv
    have hc := wordTally_count ws v
    have hpos : 0 < ws.count v := List.count_pos_iff.2 hv
    unfold cnt at hc
    cases h : (wordTally ws).lookup v with
    | none => rw [h] at hc; simp at hc; omega
    | some n => rw [h] at hc; simp at hc; rw [← hc]; exact lookup_mem h
  refine ⟨fun w hw => ?_, fun hn => ?_⟩
  · have hm := hsome w hw
    have hl := lookup_of_mem hnd hm
    have hc := wordTally_count ws w
    simp only [cnt, hl, Option.getD_some] at hc
    refine ⟨hin _ hm, fun v => ?_⟩
    by_cases hv : v ∈ ws
    · have := hmax _ (hentry v hv); simp only at this; omega
    · simp [List.count_eq_zero_of_not_mem hv]
  · cases ws with
    | nil => rfl
    | cons x xs =>
      have := hnone hn _ (hentry x (by simp))
      simp only at this
      have : 0 < (x :: xs).count x := List.count_pos_iff.2 (by simp)
      omega

/-- **`most_frequent(word_count(s))`**: 2つを続けて呼ぶと、`s` の単語（`s.split`）のうち出現回数がいちばん多い単語を返す
（どの単語の出現回数もそれ以下）。単語がなければ nil。前提は `word_count_call` と同じ。 -/
theorem most_frequent_word_count (s : String) (k : Nat) (c : Ctx) (st : St)
    (hm : c.mode = .cruby ∨ (strSplit s none).length < 9223372036854775807)
    (hfuel : (strSplit s none).length < c.fuel) :
    ∃ st', table ms (k + 1) "word_count" [.str s] c st = (.ok (.ref "Hash" st.heap.length), st') ∧
      ∃ r, table ms (k + 1) "most_frequent" [.ref "Hash" st.heap.length] c st' = (.ok r, st') ∧
        ((∃ w, r = .str w ∧ w ∈ strSplit s none ∧ ∀ v, (strSplit s none).count v ≤ (strSplit s none).count w) ∨
          (r = .nil ∧ strSplit s none = [])) := by
  refine ⟨_, word_count_call s k c st hm hfuel, optStr (best (wordTally (strSplit s none))).1, ?_, ?_⟩
  · have hlen := wordTally_length_le (strSplit s none)
    exact most_frequent_call _ k _ (.int 0) 0 c _ (by simp) (by omega)
  · obtain ⟨h1, h2⟩ := best_wordTally (strSplit s none)
    cases hb : (best (wordTally (strSplit s none))).1 with
    | none => right; exact ⟨rfl, h2 hb⟩
    | some w => left; exact ⟨w, rfl, h1 w hb⟩

end SpinelSem.Specs.WordCount
