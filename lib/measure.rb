# 長さを持つもの（size を定義するクラス）に共通のメソッドを足すモジュール
module Measure
  # 長さが limit 以下か
  def fits_in?(limit)
    size <= limit
  end

  # other より長いか（other も Measure を include したクラスのオブジェクト）
  def longer_than?(other)
    size > other.size
  end

  # 長さの n 倍
  def scaled(n)
    size * n
  end
end

# 数直線の区間 [lo, hi)。長さは hi - lo
class Segment
  include Measure
  attr_reader :lo, :hi

  def initialize(lo, hi)
    @lo = lo
    @hi = hi
  end

  def size
    hi - lo
  end
end

# 単語。長さは文字数
class Word
  include Measure
  attr_reader :text

  def initialize(text)
    @text = text
  end

  def size
    text.length
  end
end

s = Segment.new(3, 10)
w = Word.new("spinel")
puts s.fits_in?(7)
puts s.fits_in?(6)
puts w.fits_in?(5)
puts s.longer_than?(w)
puts w.longer_than?(s)
puts s.scaled(3)
puts w.scaled(2)
