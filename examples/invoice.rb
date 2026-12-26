module Invoice
  TAX_PERCENT = 10
  FREE_THRESHOLD = 5000

  def self.total(prices, delivery)
    amount = [prices.sum, 0].max
    amount + self.tax(amount) + shipping(amount, delivery)
  end

  def self.tax(amount)
    amount * TAX_PERCENT / 100
  end

  def self.shipping(amount, delivery)
    case delivery
    when "pickup"
      0
    when "express"
      900
    else
      amount >= FREE_THRESHOLD ? 0 : 500
    end
  end

  # Not the Array method: a module's own each_cons wins.
  def self.each_cons(n)
    n + 1
  end

  def self.next_window(n)
    self.each_cons(n)
  end
end
