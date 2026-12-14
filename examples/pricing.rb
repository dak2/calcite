#: (Integer, Integer) -> Integer
# requires: price >= 0
# requires: coupon >= 0
# ensures: result >= 0
# ensures: result <= price
# ensures: coupon >= price || result + coupon == price
def discounted(price, coupon)
  balance = price - coupon
  balance < 0 ? 0 : balance
end

#: (Integer, bool) -> Integer
# ensures: result >= 0
# ensures: !member || result == 0
def shipping(total, member)
  return 0 if member || total >= 5000
  500
end

#: (Integer, Integer, bool) -> Integer
# ensures: result >= 0
def checkout(price, coupon, member)
  total = discounted(price, coupon)
  total + shipping(total, member)
end
