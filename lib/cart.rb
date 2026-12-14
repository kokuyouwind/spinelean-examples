# 商品（値のオブジェクト）を配列に入れて持つ買い物かご
class Item
  attr_reader :price, :qty

  def initialize(price, qty)
    @price = price
    @qty = qty
  end

  # この商品の小計
  def subtotal
    price * qty
  end
end

class Cart
  def initialize
    @items = []
  end

  # 商品を足す。足したあとの商品の数を返す
  def add(item)
    @items.push(item)
    @items.length
  end

  # 小計の合計
  def total
    sum = 0
    @items.each { |item| sum = sum + item.subtotal }
    sum
  end

  # 個数の合計
  def count
    n = 0
    @items.each { |item| n = n + item.qty }
    n
  end
end

cart = Cart.new
puts cart.add(Item.new(120, 3))
puts cart.add(Item.new(80, 1))
puts cart.add(Item.new(500, 2))
puts cart.total
puts cart.count
