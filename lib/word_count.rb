# 文字列を空白で区切り、単語ごとの出現回数を Hash で数える（キーは最初に出てきた順）
def word_count(s)
  counts = Hash.new(0)
  s.split.each { |w| counts[w] += 1 }
  counts
end

# 数えた Hash で、いちばん多く出てきた単語（同じ回数なら先に出てきたもの。空なら nil）
def most_frequent(counts)
  best = nil
  best_n = 0
  counts.each do |w, n|
    if n > best_n
      best = w
      best_n = n
    end
  end
  best
end

c = word_count("the cat and the hat and the bat")
p c
puts c["the"]
puts c["dog"]
puts most_frequent(c)
p word_count("")
p most_frequent(word_count("  "))
