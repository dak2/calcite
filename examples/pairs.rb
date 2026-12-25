def swap(pair)
  [pair[1], pair[0]]
end

def add_pairs(left, right)
  [left[0] + right[0], left[1] + right[1]]
end

def pair_total(pair)
  a, b = pair
  a + b
end

def split_amount(total, parts)
  return [0, 0] if parts <= 0
  total.divmod(parts)
end

def share_and_rest(total, parts)
  return 0 if parts <= 0
  share, rest = split_amount(total, parts)
  share * 10 + rest
end

def ordered(a, b)
  a <= b ? [a, b] : [b, a]
end
