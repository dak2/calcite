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

def first_eligible(prices, minimum)
  prices.find { |price| price >= minimum }
end

def first_overdue(balances)
  balances.detect { |x| x.negative? }
end

def discount_for(prices, minimum)
  hit = prices.find { |price| price >= minimum }
  return 0 if hit.nil?
  hit / 2
end
