# 在庫の数を書き換えられる品物（ヒープに置くオブジェクト）を配列に入れて持つ棚
class Stock
  attr_accessor :qty

  def initialize(qty)
    @qty = qty
  end
end

# 単価のある品物。在庫の数は親の Stock の attr_accessor で読み書きする
class Product < Stock
  attr_reader :price

  def initialize(price, qty)
    super(qty)
    @price = price
  end

  # 在庫の金額
  def value
    price * qty
  end
end

class Shelf
  def initialize
    @items = []
  end

  # 品物を足す。足したあとの品物の数を返す
  def add(item)
    @items.push(item)
    @items.length
  end

  # どの品物も在庫を n 個ずつ足す
  def restock(n)
    @items.each { |item| item.qty = item.qty + n }
    nil
  end

  # 在庫の金額の合計
  def total
    sum = 0
    @items.each { |item| sum = sum + item.value }
    sum
  end
end

pen = Product.new(120, 3)
ink = Product.new(80, 0)
shelf = Shelf.new
puts shelf.add(pen)
puts shelf.add(ink)
puts shelf.total
shelf.restock(2)
puts pen.qty
puts ink.qty
puts shelf.total
pen.qty = 1
puts shelf.total
