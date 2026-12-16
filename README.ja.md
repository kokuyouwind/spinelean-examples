# spinelean-examples

[English](README.md) | 日本語

[spinelean](https://github.com/kokuyouwind/spinelean)（CRuby と [Spinel](https://github.com/matz/spinel) の両方で動く Ruby に Lean 4 の証明をつける、Spinel の非公式ツール）を使って、
**自分のリポジトリ**の Ruby のコードの性質を証明する例です。

> **実験段階:** spinelean は開発中で、Lean の定義や CLI はよく変わります。この例は spinelean 0.1.0 に固定しています（`Gemfile` の gem と、`lakefile.toml` の同じコミット）。

`lib/` の Ruby は注釈のないふつうの Ruby で、証明はその隣の `Proofs/` に置きます。spinelean は依存として使うだけで、このリポジトリの中身は spinelean に入れません。

## 例: `lib/clamp.rb`

`clamp(x, lo, hi)` について、[`Proofs/Specs/Clamp.lean`](Proofs/Specs/Clamp.lean) で次を **すべての整数** について証明しています（CRuby モード・Spinel モードの両方）。

- `clamp_call`: 状態を変えずに `clampSpec x lo hi` を返す
- `clamp_in_range`: `lo ≤ hi` なら、結果は `lo` 以上 `hi` 以下

全体の出力（`5`・`0`・`10`）の定理 `program_output` は自動で作って証明します。

## ループの例: `lib/array_loops.rb`

整数の配列の合計 `sum_of(a)`（while で前から足す）、最大値 `max_of(a)`（while で、空なら nil）、
`t` 以上の要素の数 `count_at_least(a, t)`（`a.each do |x| ... end` のブロックで外のローカル変数を書き換える）を書いています。
[`Proofs/Specs/ArrayLoops.lean`](Proofs/Specs/ArrayLoops.lean) で、**どの整数の配列** `xs` についても次を証明しています。

- `sum_of_call`: 状態を変えずに `xs.sum` を返す。Spinel モード（64 ビットの整数）では途中の和が収まることを前提にする。CRuby モードでは前提なし（`sum_of_call_cruby`）
- `max_of_call`: 空なら nil、そうでなければ `xs.max?`（Lean の最大値）を返す
- `max_of_is_max`: 空でなければ、結果 `r` は `xs` の要素で、どの要素も `r` 以下
- `count_at_least_call`: `t` 以上の要素の数を返す

ループの証明は「`i` 回まわったあと、ローカル変数は前から `i` 個についての途中の結果を持つ」という不変条件で書きます
（while は `whileM_inv_eq`、each は `each_arr_inv`）。配列はヒープの番地 `a` に整数の列 `xs` があるものとして渡します。
前提の `xs.length < c.fuel` は評価器のループの上限が足りることで、Ruby のコードを制限するものではありません。

## 配列をその場で書き換える例: `lib/array_mutate.rb`

配列の要素をその場で2倍にする `double_all(a)`（while で `a[i] = a[i] * 2`）、2つの要素を入れ替える `swap(a, i, j)`、
その場で反転する `reverse_in_place(a)`（両端から `swap` を呼ぶ）、挿入ソート `insertion_sort(a)`（while の中の while で大きい要素を後ろへずらす。条件は `&&`）を書いています。
これらのメソッドの仕事は返す値ではなくヒープを変えることなので、仕様は「呼んだあとのヒープ」で書きます。
配列 `a` はヒープの番地にある整数の列 `xs` で、呼んだあとに変わるのはその番地だけです（`st'.heap = st.heap.set a (.arr (ints ys))`）。
[`Proofs/Specs/ArrayMutate.lean`](Proofs/Specs/ArrayMutate.lean) で、**どの整数の配列** `xs` についても次を証明しています。

- `double_all_call`: 配列が `xs.map (· * 2)` になる。Spinel モードでは2倍した値が収まることを前提にする。CRuby モードでは前提なし（`double_all_call_cruby`）
- `swap_call`: `i` 番目と `j` 番目が入れ替わる（`swapL zs i j`）
- `reverse_in_place_call`: 配列が `xs.reverse` になる。ループの中の `swap` の呼び出しには `swap_call` を使う
- `insertion_sort_call`: 配列が `isort xs`（spinelean のテストプログラム集の挿入ソートの仕様）になる。`insertion_sort_sorted` は、結果が整列済みで `xs` の並べ替えであることも示す

ループの不変条件は「`i` 回まわったあとのヒープ」で書きます（たとえば反転は「両端から `i` 組を入れ替えた」`RevUpTo`）。
挿入ソートの中の while は「前の `j` 個はそのまま、`j` 番目は空き（値は何でもよい）、その後ろは `v` より大きい」です。

## Hash で単語を数える例: `lib/word_count.rb`

文字列を `split` で単語に分け、`Hash.new(0)` と `counts[w] += 1` で単語ごとの出現回数を数える `word_count(s)` と、
数えた Hash を `each` で読んで回数がいちばん多い単語を返す `most_frequent(counts)`（同じ回数なら先に出てきた単語。空なら nil）を書いています。
Hash はヒープに置かれるので、`word_count` の仕様は「呼んだあとのヒープの末尾に何が足されたか」で書きます。
[`Proofs/Specs/WordCount.lean`](Proofs/Specs/WordCount.lean) で、**どの文字列** `s` についても次を証明しています（単語の列は `s.split` の意味論 `strSplit s none`）。

- `word_count_call`: 番地 `st.heap.length` の Hash を返し、ヒープの末尾にその Hash（組は `wordTally ws`。最初に出てきた順の単語と回数、既定値は 0）と `split` が作った配列が足される。Spinel モードでは単語の数が 64 ビットに収まることを前提にする
- `wordTally_count`: `wordTally ws` での単語 `w` の回数は `ws.count w`（`w` の出現回数）
- `most_frequent_call`: 組が単語と回数の Hash について、`best ps`（回数が大きいときだけ取り替える `foldl`）の単語を返し、状態を変えない
- `most_frequent_word_count`: `word_count(s)` の結果に `most_frequent` を呼ぶと、`s` の単語のうち出現回数がどの単語以上のものを返す。nil になるのは `s` に単語がないときだけ

each のループは `each_arr_inv`（`split` の配列）と `each_hash_inv`（Hash の組）で証明しています。

## 文字列を処理する例: `lib/text_tools.rb`

大文字と小文字を区別せずに回文かを調べる `palindrome?(s)`（`downcase` と `reverse`）、`each_char` で母音を数える `count_vowels(s)`、
`split` した単語の頭文字を `upcase` してつなぐ `initials(s)` を書いています。文字列はヒープではなく値として渡ります。
`downcase`・`upcase` は ASCII の文字列だけが意味論の対象なので、その2つの仕様は `isAscii s = true` を前提にします。
[`Proofs/Specs/TextTools.lean`](Proofs/Specs/TextTools.lean) で、**どの文字列** `s` についても次を証明しています。

- `palindrome_call`: 小文字にした文字の列 `lower s` が逆から読んでも同じときだけ true を返す
- `count_vowels_call`: `s` の文字のうち a・e・i・o・u の数（`vowels s.toList`）を返す。不変条件は「前から `i` 文字の母音の数」（`each_char_inv`）
- `initials_call`: 単語の頭文字を大文字にしてつないだもの（`initialsOf`）を返す。`split` の単語は空でない（`strSplit_words`）ので `w[0]` は1文字で、単語の文字はどれも `s` の文字（`splitWs_mem`）なので ASCII

## インスタンス変数を書き換えるクラスの例: `lib/account.rb`

残高 `@balance` を持つクラス `Account` に、正の額だけ受け付ける入金 `deposit(n)`、残高が足りるときだけ減らす出金 `withdraw(n)`、
自分の `withdraw(n)` が通ったときだけ相手の `to.deposit(n)` を呼ぶ送金 `transfer(to, n)` を書いています（残高は `attr_reader`）。
`@balance` を `initialize` の外でも書き換えるので、オブジェクトはヒープに置かれます。口座は「番地 `r` のオブジェクトの `@balance` が整数 `b`」
（`BalanceAt st.heap r b`）として渡し、仕様は「返す値と、呼んだあとの残高。ほかは変わらない」（`Moved`）と書きます。
[`Proofs/Specs/Account.lean`](Proofs/Specs/Account.lean) で、**どの残高と額**についても次を証明しています。

- `deposit_call`: `n > 0` なら残高を `b + n` にして true、そうでなければ何も変えずに false（`depositSpec`）。Spinel モードでは `b + n` が 64 ビットに収まることを前提にする
- `withdraw_call`: `0 < n ≤ b` なら残高を `b - n` にして true、そうでなければ何も変えずに false（`withdrawSpec`）。`withdraw_nonneg` で、0 以上の残高は出金しても 0 以上
- `transfer_call`: 別の口座 `r` から `s` へ送金した結果と2つの残高（`transferSpec`）。中の2つの呼び出しは `withdraw_call`・`deposit_call` をそのまま使う。`transfer_total` で2つの残高の合計は変わらず、`transfer_nonneg` で残高は負にならない

## Struct の例: `lib/interval.rb`

`Interval = Struct.new(:lo, :hi) do ... end` のブロックに、`include?(x)`（`lo <= x && x <= hi`）、`width`（`hi - lo`）、
区間をずらす `shift!(d)`（`self.lo = lo + d`）、`x` を含むように広げる `cover!(x)` を書いています。`lo` での読み出しと `self.lo = ...` での書き込みは
`Struct.new` が作るメソッドの呼び出しで、spinelean の `struct_reader_call`・`struct_writer_call` がフィールド `@lo`・`@hi` の読み書きにします。
区間は「番地 `a` のオブジェクトのメンバーが `lo`・`hi`」（`IntervalAt st.heap a lo hi`）として渡します。
[`Proofs/Specs/Interval.lean`](Proofs/Specs/Interval.lean) で、**どの整数の組**についても次を証明しています。

- `include_call`: `include?(x)` は `lo ≤ x ∧ x ≤ hi` を返す（状態は変えない）
- `width_call`: `width` は `hi - lo` を返す（状態は変えない）
- `shift_call`: `shift!(d)` は自分自身を返し、区間を `[lo + d, hi + d]` にする（ほかは変えない。`Changed`）。`shift_width`・`shift_include` で、幅は変わらず、`y + d` が新しい区間に入るのは `y` が元の区間に入るときだけ
- `cover_call`: `cover!(x)` は自分自身を返し、区間を `coverSpec lo hi x` にする。`cover_contains` で、`lo ≤ hi` なら新しい区間は `x` と元の区間をどちらも含む

## 継承の例: `lib/shapes.rb`

長方形 `Rect`（`area`・`perimeter`）を継承した正方形 `Square`（initialize で `super(s, s)` を呼ぶだけ）と、額縁 `Frame`
（initialize で `super(w, h)` を呼んで `@t` を足し、`area` をオーバーライドして `super - (w - 2 * t) * (h - 2 * t)` にする）です。
どのクラスも initialize の外でインスタンス変数を書き換えないので、オブジェクトはヒープに置かない値（`.obj "Square" [("@h", h), ("@w", w)]`）になります。
spinelean は継承を「親のメソッドを子のクラスの名前で写す」形で表すので（`Square#area` の本体は `Rect#area` の本体、`Frame#area` の `super` は
`Rect#area` を `Frame` のオブジェクトで呼ぶ）、`Rect#area`・`Rect#perimeter`・`Rect#initialize` の本体の動きを**どのクラスのオブジェクトでも**の形で一度示し
（`area_run`・`perimeter_run`・`rect_init_run`）、クラスごとの定理はそれを使います。
[`Proofs/Specs/Shapes.lean`](Proofs/Specs/Shapes.lean) で、**どの大きさ**についても次を証明しています（Spinel モードでは大きさの絶対値が 2^29 以下。`Small`）。

- `rect_new`・`square_new`・`frame_new`: `Square.new(s)` は `super(s, s)` で `@w = @h = s` の `Square`、`Frame.new(w, h, t)` は `super(w, h)` で `@w`・`@h` を入れてから `@t`
- `rect_area`・`square_area`・`square_perimeter`・`frame_perimeter`: 受け継いだメソッドが `w * h`・`s * s`・`4 * s`・`2 * (w + h)` を返す
- `frame_area`: オーバーライドした `area` は、`super` で得た外側の面積から内側を引いた `frameArea w h t`。`frameArea_eq` で、それは `t * (2 * (w + h - 2 * t))`

## オブジェクトを配列に入れて持つ例: `lib/cart.rb`

単価と個数を持つ値のオブジェクト `Item`（`subtotal` は `price * qty`）を、買い物かご `Cart` の配列 `@items` に入れます。
`add(item)` は `@items.push(item)` して商品の数を返し、`total`・`count` は `@items.each` で小計・個数を足し上げます。
`Cart` は配列の番地 `a` を `@items` に持つ値のオブジェクトで、`add` が書き換えるのはヒープの番地 `a` の配列だけです。
かごの中身は単価と個数の組のリスト `items` で表し（番地 `a` の配列が `itemVals items`）、`total`・`count` は配列の each の不変条件（`each_arr_inv`）で示します。
[`Proofs/Specs/Cart.lean`](Proofs/Specs/Cart.lean) で、**どの商品のリスト**についても次を証明しています（Spinel モードでは商品の数・単価・個数の絶対値が 2^20 以下。`Small`）。

- `cart_new`: `Cart.new` はヒープの末尾に空の配列を置き、それを指すかごを返す
- `add_call`: `add(item)` は番地 `a` の配列の末尾に商品を足し、足したあとの商品の数を返す（ほかは変えない）
- `subtotal_call`・`total_call`・`count_call`: `subtotal` は `price * qty`、`total` は小計の合計 `totalSpec items`、`count` は個数の合計 `countSpec items`（状態は変えない）。`totalSpec_add`・`countSpec_add` で、商品を足すと合計はその小計・個数だけ増える

## モジュールを include する例: `lib/measure.rb`

モジュール `Measure` は `fits_in?(limit)`・`longer_than?(other)`・`scaled(n)` を持ち、どれも `self` と引数の `size` だけを使います。
区間 `Segment`（`size` は `hi - lo`）と単語 `Word`（`size` は文字数）がそれを `include` します。
spinelean は include を「モジュールのメソッドをクラスの名前で写す」形で表すので（`Segment#fits_in?` の本体は `Measure#fits_in?` の本体）、
モジュールが頼る約束を `SizeIs`（どの状態でも `size` が状態を変えずに `n` を返す）と書き、モジュールのメソッドの動きを
**`Measure` を include したどのクラスのオブジェクトでも**の形で一度示します（`fits_in_run`・`longer_than_run`・`scaled_run`）。
[`Proofs/Specs/Measure.lean`](Proofs/Specs/Measure.lean) で次を証明しています（Spinel モードでは区間の端・倍率・文字数の絶対値が 2^30 以下。`Small`）。

- `segment_size`・`word_size`: `Segment` と `Word` の `size` が約束を守る（`hi - lo` と文字数）
- `segment_new`・`word_new`: `Segment.new(lo, hi)`・`Word.new(t)` が作る値
- `segment_fits_in`・`word_fits_in`・`segment_scaled`・`word_scaled`: クラスごとの定理は、モジュールの定理にそのクラスの `size` を渡すだけ
- `segment_longer_than_word`・`word_longer_than_segment`: 別のクラスのオブジェクトとも `size` どうしで比べる。`longer_than_asymm` で両方 true にはならない

## ヒープに置いたオブジェクトを配列に入れて書き換える例: `lib/stock.rb`

`attr_accessor :qty` を持つ `Stock` と、それを継承して単価を足す `Product`（initialize で `super(qty)`）を、棚 `Shelf` の配列 `@items` に入れます。
`restock(n)` は `@items.each { |item| item.qty = item.qty + n }` で、配列ではなく要素が指す品物を書き換えます。
`Stock` が書き換えのメソッドを持つので、`super(qty)` で呼ばれる親の initialize がオブジェクトをヒープに移し、`Product` のオブジェクトはヒープの番地 `r` への参照になります。
棚の中身は品物の番地・単価・在庫の数の組のリスト `items` で表し（番地 `a` の配列が `refs items`、各番地に `ProdAt`）、同じ品物を2回入れないこと（`Nodup`）を前提にします。
[`Proofs/Specs/Stock.lean`](Proofs/Specs/Stock.lean) で次を証明しています（Spinel モードでは品物の数・単価・在庫の数・足す数の絶対値が 2^20 以下。`Small`）。

- `stock_init_run`・`product_new`: `Product.new(p, q)` はヒープの末尾に `@price`・`@qty` を持つオブジェクトを置き、その番地への参照を返す
- `qty_read`・`qty_write`・`price_read`・`value_call`: 親から受け継いだ `qty`・`qty=` が番地 `r` のオブジェクトを読み書きする。`value` は `price * qty`
- `add_call`: `add(item)` は番地 `a` の配列の末尾に品物への参照を足す
- `restock_call`: `restock(n)` のあと、どの品物も在庫が `n` 増え（`bump n`）、配列・品物でない番地・出力・ローカル変数は変わらない。証明は「`i` 個目まで足した状態」の不変条件 `RestockInv`
- `total_call`: `total` は在庫の金額の合計 `totalSpec items`（状態は変えない）。`totalSpec_bump` で、`restock(n)` のあとは単価の合計 × `n` だけ増える

## 使い方

Ruby と証明の結びつけは `spinelean.txt` のモジュール名だけで、Ruby にコメントなどは足しません。Ruby を書き換えると `gen --check` が落ちるので `gen` で作り直し、
成り立たなくなった証明は Lean のビルドで落ちます。手順とコマンドは [README.md](README.md) を見てください（`verify` が CI で呼ぶ1本です）。

`bundle install` で spinelean の gem（コマンド）を入れ、`bundle exec spinelean <コマンド>` で使います。gem の版と `lakefile.toml` の rev（その版のタグのコミット）はそろえる必要があり、違うとコマンドが止まります。

最初の `lake build` は spinelean の Lean の部分を全部ビルドするので、数十分かかることがあります。

## CI と貢献

[`.github/workflows/verify.yml`](.github/workflows/verify.yml) が、spinelean の gem を Bundler で入れ、CRuby 4.0.4・Spinel 2026.10.25 で `spinelean verify` を流します。プルリクエストでは `main` から変わった対象だけをビルド・実行し、Lean のビルドは実行の間でキャッシュします。

新しい例やよりよい証明を歓迎します。プルリクエストの前に `make verify` を流してください。証明の決まりは spinelean と同じです（`sorry`・新しい `axiom`・`native_decide` を使わない。定理が依存してよい公理は `propext`・`Classical.choice`・`Quot.sound` だけで、`spinelean audit` が確かめる）。詳しくは spinelean の [`CONTRIBUTING.ja.md`](https://github.com/kokuyouwind/spinelean/blob/main/CONTRIBUTING.ja.md)。

## ライセンス

MIT（[LICENSE](LICENSE)）。
