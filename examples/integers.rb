def net(price, coupon)
  [price - coupon, 0].max
end

def cap(value, limit)
  [value, limit].min
end

def distance(x)
  x.abs
end

def sign(x)
  return 0 if x.zero?
  x.positive? ? 1 : -1
end
