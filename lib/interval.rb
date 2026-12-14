# 閉区間 [lo, hi]（Struct.new のブロックにメソッドを書く）
Interval = Struct.new(:lo, :hi) do
  # x が区間に入っているか
  def include?(x)
    lo <= x && x <= hi
  end

  def width
    hi - lo
  end

  # 区間を d だけずらす（self.lo = ... でメンバーを書き換える）
  def shift!(d)
    self.lo = lo + d
    self.hi = hi + d
    self
  end

  # 区間を x を含むように広げる
  def cover!(x)
    if x < lo
      self.lo = x
    elsif x > hi
      self.hi = x
    end
    self
  end
end

r = Interval.new(3, 7)
puts r.include?(5)
puts r.include?(8)
puts r.width
r.shift!(10)
p r
puts r.include?(15)
r.cover!(2)
r.cover!(30)
r.cover!(20)
p r
puts r.width
