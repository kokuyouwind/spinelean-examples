# 長方形と、それを継承する正方形・額縁（継承・オーバーライド・super）
class Rect
  attr_reader :w, :h

  def initialize(w, h)
    @w = w
    @h = h
  end

  def area
    w * h
  end

  def perimeter
    2 * (w + h)
  end
end

# 正方形: 1辺 s の長方形。initialize だけを親に任せ、area・perimeter は Rect のものを使う
class Square < Rect
  def initialize(s)
    super(s, s)
  end
end

# 額縁: 外側が w × h で、幅 t の縁だけの部分。area をオーバーライドし、super で外側の面積を使う
class Frame < Rect
  attr_reader :t

  def initialize(w, h, t)
    super(w, h)
    @t = t
  end

  def area
    super - (w - 2 * t) * (h - 2 * t)
  end
end

puts Rect.new(3, 4).area
puts Square.new(5).area
puts Square.new(5).perimeter
puts Frame.new(10, 6, 1).area
puts Frame.new(10, 6, 1).perimeter
puts Frame.new(10, 6, 1).is_a?(Rect)
