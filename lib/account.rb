# 残高を持つ口座（インスタンス変数をメソッドで書き換えるクラス）
class Account
  attr_reader :balance

  def initialize(balance)
    @balance = balance
  end

  # 入金する。正の額だけ受け付け、受け付けたら true
  def deposit(n)
    if n > 0
      @balance = @balance + n
      true
    else
      false
    end
  end

  # 出金する。正の額で、残高が足りるときだけ減らして true
  def withdraw(n)
    if n > 0 && n <= @balance
      @balance = @balance - n
      true
    else
      false
    end
  end

  # 別の口座 to へ送金する。出金が通ったときだけ入金する
  def transfer(to, n)
    if withdraw(n)
      to.deposit(n)
    else
      false
    end
  end
end

a = Account.new(100)
b = Account.new(20)
puts a.deposit(50)
puts a.deposit(-5)
puts a.withdraw(30)
puts a.withdraw(500)
puts a.transfer(b, 70)
puts a.transfer(b, 1000)
puts a.balance
puts b.balance
puts a.balance + b.balance
