# 大文字と小文字を区別せずに、前から読んでも後ろから読んでも同じか
def palindrome?(s)
  t = s.downcase
  t == t.reverse
end

# 母音（a・e・i・o・u）の数
def count_vowels(s)
  n = 0
  s.each_char do |ch|
    if "aeiou".include?(ch)
      n = n + 1
    end
  end
  n
end

# 単語の頭文字を大文字にしてつないだもの
def initials(s)
  r = ""
  s.split.each { |w| r = r + w[0].upcase }
  r
end

p palindrome?("Level")
p palindrome?("spinel")
p palindrome?("")
puts count_vowels("programming in ruby")
puts count_vowels("")
puts initials("ruby kaigi miyazaki")
p initials("")
