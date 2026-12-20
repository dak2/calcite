def discounted(price, coupon)
  balance = price - coupon
  balance < 0 ? 0 : balance
end

def shipping(total, member)
  return 0 if member || total >= 5000
  500
end

def checkout(price, coupon, member)
  total = discounted(price, coupon)
  total + shipping(total, member)
end
