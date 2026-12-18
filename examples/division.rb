#: (Integer) -> Integer
# ensures: result * 3 <= x
# ensures: x < (result + 1) * 3
def quotient(x)
  x / 3
end

#: (Integer) -> Integer
# ensures: result >= 0 && result < 3
def remainder(x)
  x % 3
end

#: (Integer) -> Integer
# ensures: result * -3 >= x
def negative_quotient(x)
  x.div(-3)
end

#: (Integer) -> Integer
# ensures: result <= 0 && result > -3
def negative_remainder(x)
  x % -3
end

#: (Integer) -> bool
# ensures: result == !x.odd?
def parity(x)
  x.even?
end
