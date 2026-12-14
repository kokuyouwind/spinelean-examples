# spinelean-examples

English | [日本語](README.ja.md)

Examples of proving properties of Ruby code in **your own repository** with [spinelean](https://github.com/kokuyouwind/spinelean), an unofficial tool for writing Lean 4 proofs about plain Ruby that runs on CRuby and [Spinel](https://github.com/matz/spinel).

The Ruby files under `lib/` are ordinary Ruby with no annotations. The proofs live next to them under `Proofs/`, and spinelean itself is only a dependency. Nothing here is copied into spinelean.

## The example: `lib/clamp.rb`

```ruby
def clamp(x, lo, hi)
  if x < lo
    lo
  elsif x > hi
    hi
  else
    x
  end
end
```

[`Proofs/Specs/Clamp.lean`](Proofs/Specs/Clamp.lean) proves, for **all** integers (in both CRuby mode and Spinel mode):

- `clamp_call`: `clamp(x, lo, hi)` returns `clampSpec x lo hi` without changing any state.
- `clamp_in_range`: if `lo ≤ hi`, the result `r` satisfies `lo ≤ r ≤ hi`.

The theorem `program_output` (the whole script prints `5`, `0`, `10`) is generated and proved automatically.

## Layout

| Path | What | Edit by hand? |
| --- | --- | --- |
| `lib/*.rb` | Ruby code to prove things about | yes |
| `spinelean.txt` | proof targets (`path Module`) | via `spinelean add` |
| `Proofs/Gen/<Module>.lean` | the Ruby AST and its readable Lean translation | no (generated) |
| `Proofs/Specs/<Module>.lean` | theorems; above the marker is generated, below is yours | below the marker |
| `lakefile.toml` | pins spinelean's Lean part as a Lake git dependency (`rev`) | when upgrading |

Ruby and proofs are linked only by the module name in `spinelean.txt`, so the Ruby stays untouched. If you change a Ruby file, `spinelean gen --check` fails until you regenerate (`spinelean gen`), and any proof that no longer holds for the new code fails to build.

## Setup

You need a CRuby (4.0.x, for Prism), a [Spinel](https://github.com/matz/spinel) build, and `elan` (the Lean toolchain installs from `lean-toolchain`).

```sh
git clone https://github.com/kokuyouwind/spinelean ../spinelean   # check out the commit pinned in lakefile.toml
(cd ../spinelean/lean && lake build spinel-sem)                   # the semantics CLI used by bin/spinelean
export CRUBY=/path/to/ruby SPINEL=/path/to/spinel
lake build                                                        # first build compiles spinelean's Lean part (slow, see below)
```

> The first `lake build` compiles the whole Lean semantics and can take tens of minutes. Later builds only rebuild what changed.

## Commands

Run them with `$CRUBY ../spinelean/bin/spinelean <command>` from this directory (the directory with `spinelean.txt` is the project root).

| Command | What it does |
| --- | --- |
| `init` | create `lakefile.toml`, `lean-toolchain`, `spinelean.txt` (already done here) |
| `check lib/foo.rb` | is the file readable, and is its behavior defined in the semantics? unsupported lines are listed with rewrite hints |
| `add lib/foo.rb Foo` | register a target, generate `Proofs/Gen/Foo.lean` and `Proofs/Specs/Foo.lean`, prove the whole-program output |
| `add lib/foo.rb Foo --by-spec` | same, but only state the output and give a proof scaffold (for heavy programs) |
| `gen [--check]` | regenerate (or just check) `Proofs/Gen/` |
| `specs` | generated parts match the Ruby, no `sorry` left |
| `audit` | every theorem uses only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `native_decide`, `axiom`, `unsafe` |
| `verify` | everything above, plus `lake build` and a CRuby / Spinel / Lean-semantics differential run, in one command |
| `verify --since REF` | same, but `lake build` and the differential run are limited to targets changed since `REF` (e.g. `--since origin/main` on a PR, `--since HEAD` locally for uncommitted changes) |

Adding your own proof: `add` a Ruby file, then write theorems under the marker in `Proofs/Specs/<Module>.lean`. The guide is [`docs/spinelean-spec-guide.md`](https://github.com/kokuyouwind/spinelean/blob/main/docs/spinelean-spec-guide.md) in spinelean.

## What is trusted

Lean checks the proofs. The step from Ruby source to the Lean AST (Prism and spinelean's `harness/ast.rb`) and the Lean semantics itself are trusted; the semantics is cross-checked against CRuby and Spinel by differential testing, which `verify` runs on your files. See spinelean's [`docs/trust-boundary.md`](https://github.com/kokuyouwind/spinelean/blob/main/docs/trust-boundary.md).

## License

MIT. See [LICENSE](LICENSE).
