def average(total, count)
  count == 0 ? 0 : total / count
end

def share(amount, parts)
  return 0 if parts <= 0
  amount / parts
end

def divisible?(x, size)
  size != 0 && x % size == 0
end

def per_item(total, items)
  return 0 if items.zero?
  total.div(items)
end

def remainder_of(x, y)
  y.zero? ? x : x % y
end

def floor_div(x, y)
  y > 0 ? x / y : (y < 0 ? x / y : 0)
end
