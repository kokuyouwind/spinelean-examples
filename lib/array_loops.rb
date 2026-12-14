# 整数の配列の合計（while で前から足していく）
def sum_of(a)
  s = 0
  i = 0
  while i < a.size
    s = s + a[i]
    i = i + 1
  end
  s
end

# 整数の配列の最大値（空なら nil）
def max_of(a)
  if a.size == 0
    nil
  else
    m = a[0]
    i = 1
    while i < a.size
      if a[i] > m
        m = a[i]
      end
      i = i + 1
    end
    m
  end
end

# t 以上の要素の数（each で数える）
def count_at_least(a, t)
  n = 0
  a.each do |x|
    if x >= t
      n = n + 1
    end
  end
  n
end

xs = [3, 1, 4, 1, 5, 9, 2, 6]
puts sum_of(xs)
puts max_of(xs)
puts sum_of([])
p max_of([])
puts max_of([-7, -2, -5])
puts count_at_least(xs, 4)
puts count_at_least([], 0)
