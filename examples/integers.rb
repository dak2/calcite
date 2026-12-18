#: (Integer, Integer) -> Integer
# ensures: result >= 0
# ensures: result == (price < coupon ? 0 : price - coupon)
def net(price, coupon)
  [price - coupon, 0].max
end

#: (Integer, Integer) -> Integer
# ensures: result <= limit
def cap(value, limit)
  [value, limit].min
end

#: (Integer) -> Integer
# ensures: !result.negative?
def distance(x)
  x.abs
end

#: (Integer) -> Integer
# ensures: result.zero? == x.zero?
def sign(x)
  return 0 if x.zero?
  x.positive? ? 1 : -1
end
