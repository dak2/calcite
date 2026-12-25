def element(xs, i)
  return 0 if i < 0 || i >= xs.size
  xs[i]
end

def head_or(xs, fallback)
  xs.empty? ? fallback : xs.first
end

def last_or_zero(xs)
  xs.size > 0 ? xs.last : 0
end

def smallest(xs)
  return 0 if xs.empty?
  xs.sort.first
end

def largest_or(xs, fallback)
  xs.any? ? xs.sort.last : fallback
end

def distinct_count(xs)
  xs.uniq.size
end

def ascending(xs)
  xs.sort
end

def distinct(xs)
  xs.uniq
end

def zeroth(xs)
  xs.any? ? xs[0] : 0
end

def lookup(xs, i)
  xs.size > i && i > -1 ? xs[i] : 0
end

def first_distinct(xs)
  xs.empty? ? 0 : xs.uniq.reverse.first
end

def head_two(xs)
  xs.take(2)
end

def top(xs, n)
  n >= 0 ? xs.sort.reverse.take(n) : []
end

def skip_total(xs, n)
  return 0 if n < 0
  xs.drop(n).sum
end

def head_n(xs, n)
  n >= 0 ? xs.first(n) : []
end

def tail_two(xs)
  xs.last(2)
end

def tail_n(xs, n)
  n >= 0 ? xs.last(n) : []
end

def spin(xs, n)
  n >= 0 ? xs.rotate(n) : xs
end

def next_in_line(xs)
  xs.rotate
end

#: (Array[Integer], Integer) -> Array[Integer]
def repeated(xs, n)
  n >= 0 ? xs * n : xs
end

#: (String, Integer) -> String
def echoed(text, n)
  n >= 0 ? text * n : text
end

#: (Array[Integer]) -> Array[Integer]
def tripled(xs)
  xs * 3
end

def cheapest(xs, n)
  n >= 0 ? xs.min(n) : []
end

def priciest(xs, n)
  n >= 0 ? xs.max(n) : []
end

def largest_plus_one(xs)
  xs.empty? ? 0 : xs.sort { |a, b| b <=> a }.first + 1
end
