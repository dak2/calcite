#: (Array[Integer], Integer) -> Array[Integer]
# ensures: result.length == values.length
def offset(values, delta)
  values.map { |x| x + delta }
end

#: (Array[Integer], Integer) -> Integer
def subtotal(prices, coupon)
  prices.select { |p| p > coupon }.map { |p| p - coupon }.sum
end

#: (Array[Integer]) -> bool
# ensures: !values.empty? || result
def valid(values)
  values.all? { |x| x >= 0 }
end

#: (Array[Integer]) -> bool
# ensures: !balances.empty? || !result
def overdue(balances)
  balances.any? { |x| x.negative? }
end
