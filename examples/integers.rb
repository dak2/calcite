#: (Integer, Integer) -> Integer
def net(price, coupon)
  [price - coupon, 0].max
end

#: (Integer, Integer) -> Integer
def cap(value, limit)
  [value, limit].min
end

#: (Integer) -> Integer
def distance(x)
  x.abs
end

#: (Integer) -> Integer
def sign(x)
  return 0 if x.zero?
  x.positive? ? 1 : -1
end
