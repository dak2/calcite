def cheapest(prices)
  prices.sort.first
end

def newest(ids)
  ids.last
end

def head_or(xs, fallback)
  x = xs.first
  x.nil? ? fallback : x + 1
end

def positive_or_nil(x)
  x > 0 ? x : nil
end

def label(xs)
  best = xs.sort.last
  return -1 if best.nil?
  best * 2
end

def unwrap_or(x, fallback)
  return fallback if x.nil?
  x
end

def same_head?(xs, ys)
  xs.first == ys.first
end

def missing?(xs)
  xs.first.nil?
end

def absent?(x)
  x == nil
end

def increment(xs)
  x = xs.first
  return 0 if x.nil?
  x += 1
  x
end

def share(xs)
  x = xs.first
  return 0 if x.nil? || x.zero?
  6 / x
end

def rank(x)
  case x
  when 1 then 1
  when 2 then nil
  else nil
  end
end

def first_zero?(xs)
  0 == xs.first
end

def last_index(xs, n)
  x = xs.first
  i = 0
  while i < n
    x = i
    i += 1
  end
  x
end
