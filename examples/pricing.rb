#: (Integer, Integer) -> Integer
def discounted(price, coupon)
  balance = price - coupon
  balance < 0 ? 0 : balance
end

#: (Integer, bool) -> Integer
def shipping(total, member)
  return 0 if member || total >= 5000
  500
end

#: (Integer, Integer, bool) -> Integer
def checkout(price, coupon, member)
  total = discounted(price, coupon)
  total + shipping(total, member)
end
