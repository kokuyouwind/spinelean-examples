# 配列の要素をその場で2倍にする（while で添字を進めて a[i] = ... で書き換える）
def double_all(a)
  i = 0
  while i < a.size
    a[i] = a[i] * 2
    i = i + 1
  end
  a
end

# a[i] と a[j] を入れ替える
def swap(a, i, j)
  t = a[i]
  a[i] = a[j]
  a[j] = t
  nil
end

# 配列をその場で反転する（両端から swap で入れ替えていく）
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

# 挿入ソート（その場で並べ替える）。i 番目の値 v より大きいものを1つずつ後ろへずらし、空いた所に v を入れる
def insertion_sort(a)
  i = 1
  while i < a.size
    v = a[i]
    j = i
    while j > 0 && a[j - 1] > v
      a[j] = a[j - 1]
      j = j - 1
    end
    a[j] = v
    i = i + 1
  end
  a
end

xs = [3, 1, 4, 1, 5]
double_all(xs)
p xs
reverse_in_place(xs)
p xs
ys = [5, 2, 9, 1, 5, 6, 2]
insertion_sort(ys)
p ys
p reverse_in_place([])
p reverse_in_place([8])
p insertion_sort([])
p insertion_sort([3, 2, 1])
