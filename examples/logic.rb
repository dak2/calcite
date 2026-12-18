#: (Integer, bool) -> bool
def active(x, b)
  return false unless b
  x != 0
end
#: (Integer) -> Integer
def magnitude(x)
  if x < 0
    -x
  elsif x == 0
    0
  else
    x
  end
end
