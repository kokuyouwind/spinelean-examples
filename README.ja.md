# spinelean-examples

[English](README.md) | 日本語

[spinelean](https://github.com/kokuyouwind/spinelean)（CRuby と [Spinel](https://github.com/matz/spinel) の両方で動く Ruby に Lean 4 の証明をつける、Spinel の非公式ツール）を使って、
**自分のリポジトリ**の Ruby のコードの性質を証明する例です。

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

## 使い方

Ruby と証明の結びつけは `spinelean.txt` のモジュール名だけで、Ruby にコメントなどは足しません。Ruby を書き換えると `gen --check` が落ちるので `gen` で作り直し、
成り立たなくなった証明は Lean のビルドで落ちます。手順とコマンドは [README.md](README.md) を見てください（`verify` が CI で呼ぶ1本です）。

最初の `lake build` は spinelean の Lean の部分を全部ビルドするので、数十分かかることがあります。

## ライセンス

MIT（[LICENSE](LICENSE)）。
