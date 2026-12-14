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

## 使い方

Ruby と証明の結びつけは `spinelean.txt` のモジュール名だけで、Ruby にコメントなどは足しません。Ruby を書き換えると `gen --check` が落ちるので `gen` で作り直し、
成り立たなくなった証明は Lean のビルドで落ちます。手順とコマンドは [README.md](README.md) を見てください（`verify` が CI で呼ぶ1本です）。

最初の `lake build` は spinelean の Lean の部分を全部ビルドするので、数十分かかることがあります。

## ライセンス

MIT（[LICENSE](LICENSE)）。
