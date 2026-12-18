def checkout(price, coupon, member)
  net = discounted(price, coupon)
  net + shipping(net, member)
end

def discounted(amount, voucher)
  [amount - voucher, 0].max
end

def shipping(total, member)
  return 0 if member
  total < 5000 ? 500 : 0
end
