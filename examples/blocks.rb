def offset(values, delta)
  values.map { |x| x + delta }
end

def subtotal(prices, coupon)
  prices.select { |p| p > coupon }.map { |p| p - coupon }.sum
end

def valid(values)
  values.all? { |x| x >= 0 }
end

def overdue(balances)
  balances.any? { |x| x.negative? }
end
