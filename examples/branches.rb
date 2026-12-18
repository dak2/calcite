#: (Integer, bool) -> Integer
# ensures: result >= 0
def adjust(price, member)
  price += 10
  unless member
    fee = 5
    price += fee
    [price, 0].max
  else
    price -= 20
    [price, 0].max
  end
end

#: (Integer) -> Integer
# ensures: result == x.abs * 2
def scaled(x)
  if x < 0
    x *= -2
  elsif x > 0
    doubled = x * 2
    doubled
  else
    0
  end
end
