module Invoice
  TAX_PERCENT = 10
  FREE_THRESHOLD = 5000

  #: (Array[Integer], String) -> Integer
  def self.total(prices, delivery)
    amount = [prices.sum, 0].max
    amount + self.tax(amount) + shipping(amount, delivery)
  end

  #: (Integer) -> Integer
  def self.tax(amount)
    amount * TAX_PERCENT / 100
  end

  #: (Integer, String) -> Integer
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
end
