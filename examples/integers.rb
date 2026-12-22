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

def bounded(x)
  x.clamp(0, 100)
end

def in_band(x, low, high)
  x.between?(low, high)
end

def swing(x)
  x.clamp(-5, 5)
end
