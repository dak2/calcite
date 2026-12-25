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

def square(x)
  x ** 2
end

def next_after(x)
  x.succ.pred.succ
end

def compound(x)
  x ** 3 + x ** 0
end

def common_step(a, b)
  a.gcd(b)
end

def shared_cycle(a, b)
  a.lcm(b)
end

def ordering(a, b)
  a <=> b
end
