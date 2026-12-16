# spinelean-examples

English | [日本語](README.ja.md)

Examples of proving properties of Ruby code in **your own repository** with [spinelean](https://github.com/kokuyouwind/spinelean), an unofficial tool for writing Lean 4 proofs about plain Ruby that runs on CRuby and [Spinel](https://github.com/matz/spinel).

> **Status: experimental.** spinelean is under active development, and its Lean definitions and CLI change often. These examples pin spinelean 0.1.0: the gem in `Gemfile` and the same commit in `lakefile.toml`.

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

## The example with loops: `lib/array_loops.rb`

```ruby
def sum_of(a)
  s = 0
  i = 0
  while i < a.size
    s = s + a[i]
    i = i + 1
  end
  s
end
```

The file also has `max_of(a)` (a `while` loop that keeps the largest element so far, `nil` for an empty array) and `count_at_least(a, t)` (counts with `a.each do |x| ... end`, writing to a local variable outside the block). [`Proofs/Specs/ArrayLoops.lean`](Proofs/Specs/ArrayLoops.lean) proves, for **every** integer array `xs`:

- `sum_of_call`: `sum_of(a)` returns `xs.sum` without changing any state. In Spinel mode (64-bit integers) it assumes that the partial sums fit; `sum_of_call_cruby` drops that assumption for CRuby mode.
- `max_of_call`: `max_of(a)` returns `nil` for an empty array, otherwise `xs.max?` (Lean's own maximum).
- `max_of_is_max`: for a non-empty array, the result `r` is an element of `xs`, and every element is `≤ r`.
- `count_at_least_call`: `count_at_least(a, t)` returns the number of elements `≥ t`.

Each loop proof states a loop invariant: "after `i` steps, the local variables hold the result for the first `i` elements" (`whileM_inv_eq` for `while`, `each_arr_inv` for `each`). The array is passed as a heap address `a` that holds the integers `xs`. The assumption `xs.length < c.fuel` says that the evaluator's loop bound is large enough; it does not limit the Ruby code.

## The example that changes an array in place: `lib/array_mutate.rb`

```ruby
def reverse_in_place(a)
  i = 0
  j = a.size - 1
  while i < j
    swap(a, i, j)
    i = i + 1
    j = j - 1
  end
  a
end
```

The file also has `double_all(a)` (`a[i] = a[i] * 2` in a `while` loop), `swap(a, i, j)`, and `insertion_sort(a)` (a `while` loop inside a `while` loop that shifts larger elements right, joined with `&&`). These methods return nothing interesting: what they do is change the heap. So each spec says what the heap is after the call. The array `a` lives at a heap address that holds the integers `xs`, and after the call only that address has changed (`st'.heap = st.heap.set a (.arr (ints ys))`). [`Proofs/Specs/ArrayMutate.lean`](Proofs/Specs/ArrayMutate.lean) proves, for **every** integer array `xs`:

- `double_all_call`: the array becomes `xs.map (· * 2)`. In Spinel mode it assumes that the doubled values fit; `double_all_call_cruby` drops that assumption.
- `swap_call`: elements `i` and `j` trade places (`swapL zs i j`).
- `reverse_in_place_call`: the array becomes `xs.reverse`. The proof reuses `swap_call` for the call inside the loop.
- `insertion_sort_call`: the array becomes `isort xs`, the insertion sort from spinelean's own test programs. `insertion_sort_sorted` adds that the result is sorted and is a permutation of `xs`.

Each loop invariant describes the heap after `i` steps, for example "the first `i` pairs from both ends are swapped" (`RevUpTo`). The inner loop of the insertion sort uses "the first `j` elements are untouched, slot `j` holds any value, and every element after it is larger than `v`".

## The example that counts words with a Hash: `lib/word_count.rb`

```ruby
def word_count(s)
  counts = Hash.new(0)
  s.split.each { |w| counts[w] += 1 }
  counts
end
```

The file also has `most_frequent(counts)` (walks the Hash with `each` and keeps the word with the largest count so far; on a tie the earlier word wins, and it returns `nil` for an empty Hash). A Hash lives on the heap, so `word_count` returns a new heap address, and its spec says what was appended to the heap. [`Proofs/Specs/WordCount.lean`](Proofs/Specs/WordCount.lean) proves, for **every** string `s` (its words are `strSplit s none`, the semantics of `s.split`):

- `word_count_call`: the call returns the Hash at `st.heap.length`, and the heap gains that Hash (entries `wordTally ws`, the words in first-seen order with their counts, default `0`) and the array that `split` made. In Spinel mode it assumes that the number of words fits in 64 bits.
- `wordTally_count`: the count of a word `w` in `wordTally ws` is `ws.count w`, the number of times `w` occurs.
- `most_frequent_call`: for a Hash whose entries are words and counts, the call returns the word picked by `best ps` (a `foldl` that only replaces on a strictly larger count) and changes no state.
- `most_frequent_word_count`: calling `word_count(s)` and then `most_frequent` on the result returns a word of `s` that occurs at least as often as every other word, or `nil` exactly when `s` has no words.

The `each` loops are proved with `each_arr_inv` (over the array from `split`) and `each_hash_inv` (over the Hash entries).

## The example that works on strings: `lib/text_tools.rb`

```ruby
def count_vowels(s)
  n = 0
  s.each_char do |ch|
    if "aeiou".include?(ch)
      n = n + 1
    end
  end
  n
end
```

The file also has `palindrome?(s)` (`downcase`, then compare with `reverse`) and `initials(s)` (joins `w[0].upcase` for each word of `s.split`). Strings are passed as values, not heap objects. `downcase` and `upcase` are defined in the semantics only for ASCII strings, so those specs assume `isAscii s = true`. [`Proofs/Specs/TextTools.lean`](Proofs/Specs/TextTools.lean) proves, for **every** string `s`:

- `palindrome_call`: returns `true` exactly when `lower s` (the characters made lowercase) reads the same backwards.
- `count_vowels_call`: returns the number of characters of `s` that are `a`, `e`, `i`, `o` or `u` (`vowels s.toList`). The loop invariant is "after `i` characters, `n` is the number of vowels among the first `i`" (`each_char_inv`).
- `initials_call`: returns the first letter of each word, made uppercase, joined (`initialsOf`). The proof uses that `split` never yields an empty word (`strSplit_words`), so `w[0]` is one character, and that every character of a word comes from `s` (`splitWs_mem`), so it is ASCII.

## The example with a class that changes its instance variables: `lib/account.rb`

```ruby
class Account
  attr_reader :balance

  def initialize(balance)
    @balance = balance
  end

  def withdraw(n)
    if n > 0 && n <= @balance
      @balance = @balance - n
      true
    else
      false
    end
  end
  # ...
end
```

The class also has `deposit(n)` (accepts only a positive amount) and `transfer(to, n)` (calls `withdraw(n)` on itself, then `to.deposit(n)` on the other account only if the withdrawal went through). Because `@balance` changes outside `initialize`, each `Account` lives on the heap: an account is a heap address `r` whose `@balance` is the integer `b` (`BalanceAt st.heap r b`). Each spec says what the method returns and what the balance is after the call, and that nothing else changes (`Moved`). [`Proofs/Specs/Account.lean`](Proofs/Specs/Account.lean) proves, for **every** balance and amount:

- `deposit_call`: returns `(depositSpec b n).1` and leaves the balance at `(depositSpec b n).2`, that is `b + n` and `true` if `n > 0`, otherwise `b` and `false`. In Spinel mode it assumes that `b + n` fits in 64 bits.
- `withdraw_call`: the same with `withdrawSpec`: `b - n` and `true` if `0 < n ≤ b`, otherwise nothing changes. `withdraw_nonneg` adds that a balance that is `≥ 0` stays `≥ 0`.
- `transfer_call`: for two different accounts `r` and `s`, returns `(transferSpec b1 b2 n).1` and leaves the balances at `(transferSpec b1 b2 n).2`. The proof reuses `withdraw_call` and `deposit_call` for the two calls inside. `transfer_total` adds that the sum of the two balances does not change, and `transfer_nonneg` that no balance goes below zero.

## The example with a Struct: `lib/interval.rb`

```ruby
Interval = Struct.new(:lo, :hi) do
  def include?(x)
    lo <= x && x <= hi
  end

  def shift!(d)
    self.lo = lo + d
    self.hi = hi + d
    self
  end
  # ...
end
```

The block also defines `width` (`hi - lo`) and `cover!(x)` (moves `lo` or `hi` so that the interval contains `x`). The members are read with `lo` and written with `self.lo = ...`, which are the reader and writer methods that `Struct.new` defines. spinelean's `struct_reader_call` and `struct_writer_call` turn those calls into reading and writing the fields `@lo` and `@hi`. An interval is a heap address `a` whose members are `lo` and `hi` (`IntervalAt st.heap a lo hi`). [`Proofs/Specs/Interval.lean`](Proofs/Specs/Interval.lean) proves, for **every** pair of integers:

- `include_call`: `include?(x)` returns `lo ≤ x ∧ x ≤ hi` without changing any state.
- `width_call`: `width` returns `hi - lo` without changing any state.
- `shift_call`: `shift!(d)` returns the interval itself and makes it `[lo + d, hi + d]`; nothing else changes (`Changed`). `shift_width` and `shift_include` add that the width stays the same and that `y + d` is in the new interval exactly when `y` was in the old one.
- `cover_call`: `cover!(x)` returns the interval itself and makes it `coverSpec lo hi x`. `cover_contains` adds that, if `lo ≤ hi`, the new interval contains both `x` and the old interval.

## The example with inheritance: `lib/shapes.rb`

```ruby
class Rect
  attr_reader :w, :h

  def initialize(w, h)
    @w = w
    @h = h
  end

  def area
    w * h
  end
  # perimeter is 2 * (w + h)
end

class Square < Rect
  def initialize(s)
    super(s, s)
  end
end

class Frame < Rect            # only the border of width t
  attr_reader :t
  def initialize(w, h, t)
    super(w, h)
    @t = t
  end

  def area
    super - (w - 2 * t) * (h - 2 * t)
  end
end
```

None of these classes changes an instance variable after `initialize`, so their objects are plain values (`.obj "Square" [("@h", h), ("@w", w)]`), not heap addresses. spinelean represents inheritance by copying the parent's methods into the child under the child's name: `Square#area` has the body of `Rect#area`, and `super` inside `Frame#area` calls `Rect#area` with the `Frame` object. So the proofs show once what the bodies of `Rect#area`, `Rect#perimeter` and `Rect#initialize` do for an object of **any** class (`area_run`, `perimeter_run`, `rect_init_run`), and each class's theorem uses them. [`Proofs/Specs/Shapes.lean`](Proofs/Specs/Shapes.lean) proves, for **every** size (in Spinel mode, sizes up to 2^29 so that every step fits in 64 bits, `Small`):

- `rect_new`, `square_new`, `frame_new`: `Square.new(s)` is a `Square` with `@w = @h = s` (built by `super(s, s)`), and `Frame.new(w, h, t)` sets `@w` and `@h` through `super(w, h)` and then `@t`.
- `rect_area`, `square_area`, `square_perimeter`, `frame_perimeter`: the inherited methods give `w * h`, `s * s`, `4 * s` and `2 * (w + h)`.
- `frame_area`: the overriding `area` returns `frameArea w h t`, the outer area minus the inner one; `super` gives the outer area. `frameArea_eq` adds that this equals `t * (2 * (w + h - 2 * t))`.

## The example with objects in an array: `lib/cart.rb`

```ruby
class Item
  attr_reader :price, :qty
  # initialize(price, qty) sets @price and @qty

  def subtotal
    price * qty
  end
end

class Cart
  def initialize
    @items = []
  end

  def add(item)
    @items.push(item)
    @items.length
  end

  def total
    sum = 0
    @items.each { |item| sum = sum + item.subtotal }
    sum
  end
  # count adds up qty the same way
end
```

An `Item` is a value object; a `Cart` holds the heap address `a` of its `@items` array, and `add` changes only that array. The contents of a cart are a list of `(price, qty)` pairs `items`, and the array at `a` holds `itemVals items`. `total` and `count` are proved with the invariant of `Array#each` (`each_arr_inv`): after `i` items, `sum` is the total of the first `i`. [`Proofs/Specs/Cart.lean`](Proofs/Specs/Cart.lean) proves, for **every** list of items (in Spinel mode, at most 2^20 items with prices and quantities up to 2^20, `Small`):

- `cart_new`: `Cart.new` puts an empty array at the end of the heap and returns a cart that points to it.
- `add_call`: `add(item)` appends the item to the array at `a` and returns the new number of items; nothing else changes.
- `subtotal_call`, `total_call`, `count_call`: `subtotal` is `price * qty`, `total` is `totalSpec items` (the sum of the subtotals) and `count` is `countSpec items` (the sum of the quantities), without changing any state. `totalSpec_add` and `countSpec_add` add that adding an item raises them by its subtotal and its quantity.

## The example with a module: `lib/measure.rb`

The module `Measure` defines `fits_in?(limit)`, `longer_than?(other)` and `scaled(n)`. Each of them uses only `size` of `self` and of the argument. `Segment` (`size` is `hi - lo`) and `Word` (`size` is the number of characters) include it.

spinelean models `include` by copying the module's methods under the class's name (the body of `Segment#fits_in?` is the body of `Measure#fits_in?`). So the contract the module relies on is written as `SizeIs` (in every state, `size` returns `n` and changes nothing), and the module's methods are proved once for **an object of any class that includes `Measure`** (`fits_in_run`, `longer_than_run`, `scaled_run`). [`Proofs/Specs/Measure.lean`](Proofs/Specs/Measure.lean) proves (in Spinel mode, the ends, the factor and the length are at most 2^30, `Small`):

- `segment_size`, `word_size`: the `size` of `Segment` and `Word` keeps the contract (`hi - lo` and the length).
- `segment_new`, `word_new`: the values that `Segment.new(lo, hi)` and `Word.new(t)` build.
- `segment_fits_in`, `word_fits_in`, `segment_scaled`, `word_scaled`: each class's theorem only passes that class's `size` to the module's theorem.
- `segment_longer_than_word`, `word_longer_than_segment`: objects of different classes compare by `size`. `longer_than_asymm` adds that both cannot be true.

## The example that changes heap objects in an array: `lib/stock.rb`

```ruby
class Stock
  attr_accessor :qty
  # initialize(qty) sets @qty
end

class Product < Stock
  attr_reader :price
  # initialize(price, qty) calls super(qty) and sets @price

  def value
    price * qty
  end
end

class Shelf
  # initialize sets @items = [], add(item) pushes like Cart#add

  def restock(n)
    @items.each { |item| item.qty = item.qty + n }
    nil
  end
  # total adds up item.value like Cart#total
end
```

`Stock` has a writer, so its objects live on the heap. `Product` writes nothing itself, but `super(qty)` runs the parent's `initialize`, which moves the new object to the heap, so a `Product` is a reference to a heap address `r`. `restock` changes the products that the array elements point to, not the array. The contents of a shelf are a list `items` of `(address, price, qty)`: the array at `a` holds `refs items` and each address holds `ProdAt`. The same product must not be in the shelf twice (`Nodup`), because `restock` would add `n` to it twice. [`Proofs/Specs/Stock.lean`](Proofs/Specs/Stock.lean) proves (in Spinel mode, the number of products, the prices, the quantities and `n` are at most 2^20, `Small`):

- `stock_init_run`, `product_new`: `Product.new(p, q)` puts an object with `@price` and `@qty` at the end of the heap and returns a reference to it.
- `qty_read`, `qty_write`, `price_read`, `value_call`: the inherited `qty` and `qty=` read and write the object at `r`; `value` is `price * qty`.
- `add_call`: `add(item)` appends a reference to the array at `a`.
- `restock_call`: after `restock(n)`, every product has `n` more in stock (`bump n`), and the array, the other addresses, the output and the local variables are unchanged. The proof uses the invariant `RestockInv` (the state after the first `i` products).
- `total_call`: `total` is `totalSpec items`, the sum of `price * qty`, and changes nothing. `totalSpec_bump` adds that after `restock(n)` it grows by `n` times the sum of the prices.

## Layout

| Path | What | Edit by hand? |
| --- | --- | --- |
| `lib/*.rb` | Ruby code to prove things about | yes |
| `spinelean.txt` | proof targets (`path Module`) | via `spinelean add` |
| `Proofs/Gen/<Module>.lean` | the Ruby AST and its readable Lean translation | no (generated) |
| `Proofs/Specs/<Module>.lean` | theorems; above the marker is generated, below is yours | below the marker |
| `Gemfile` | the spinelean gem (the CLI) | when upgrading |
| `lakefile.toml` | pins spinelean's Lean part as a Lake git dependency (`rev`, the commit of the gem's version tag) | when upgrading |

Ruby and proofs are linked only by the module name in `spinelean.txt`, so the Ruby stays untouched. If you change a Ruby file, `spinelean gen --check` fails until you regenerate (`spinelean gen`), and any proof that no longer holds for the new code fails to build.

## Setup

You need a CRuby (4.0.x, for Prism), a [Spinel](https://github.com/matz/spinel) build, and `elan` (the Lean toolchain installs from `lean-toolchain`).

```sh
bundle install                                  # installs the spinelean gem (the CLI)
export CRUBY=/path/to/ruby SPINEL=/path/to/spinel
lake build                                      # fetches spinelean's Lean part and builds it with Proofs/ (slow the first time)
```

The gem and the Lake dependency must be the same release: `rev` in `lakefile.toml` is the commit of spinelean's tag `v0.1.0`, and the commands stop if they differ. To upgrade, change both the version in `Gemfile` and `rev`, then run `bundle update spinelean` and `lake update spinelean`.

> The first `lake build` compiles the whole Lean semantics and can take tens of minutes. Later builds only rebuild what changed.

## Commands

Run them with `bundle exec spinelean <command>` from this directory (the directory with `spinelean.txt` is the project root).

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

Adding your own proof: `add` a Ruby file, then write theorems under the marker in `Proofs/Specs/<Module>.lean`. The guide is [`docs/spinelean-spec-guide.en.md`](https://github.com/kokuyouwind/spinelean/blob/main/docs/spinelean-spec-guide.en.md) in spinelean.

## CI

[`.github/workflows/verify.yml`](.github/workflows/verify.yml) installs the spinelean gem with Bundler and runs `spinelean verify` with CRuby 4.0.4, and Spinel 2026.10.25. On a pull request it builds and runs only the targets changed since `main`. The Lean builds are cached between runs.

## What is trusted

Lean checks the proofs. The step from Ruby source to the Lean AST (Prism and spinelean's `harness/ast.rb`) and the Lean semantics itself are trusted; the semantics is cross-checked against CRuby and Spinel by differential testing, which `verify` runs on your files. See spinelean's [`docs/trust-boundary.en.md`](https://github.com/kokuyouwind/spinelean/blob/main/docs/trust-boundary.en.md).

## Contributing

New examples and better proofs are welcome. Run `make verify` before you open a pull request. The proof rules are the same as spinelean's: no `sorry`, no new `axiom`, no `native_decide`, and theorems may depend only on `propext`, `Classical.choice`, and `Quot.sound` (`spinelean audit` checks this). See spinelean's [`CONTRIBUTING.md`](https://github.com/kokuyouwind/spinelean/blob/main/CONTRIBUTING.md).

## License

MIT. See [LICENSE](LICENSE).
