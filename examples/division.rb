#: (Integer) -> Integer
def quotient(x)
  x / 3
end

#: (Integer) -> Integer
def remainder(x)
  x % 3
end

#: (Integer) -> Integer
def negative_quotient(x)
  x.div(-3)
end

#: (Integer) -> Integer
def negative_remainder(x)
  x % -3
end

#: (Integer) -> bool
def parity(x)
  x.even?
end
