#: (Integer, bool) -> bool
# ensures: result == (b && x != 0)
def active(x, b)
  return false unless b
  x != 0
end
#: (Integer) -> Integer
# ensures: result >= 0
def magnitude(x)
  if x < 0
    -x
  elsif x == 0
    0
  else
    x
  end
end
