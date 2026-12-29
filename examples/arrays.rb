def total(prices)
  prices.empty? ? 0 : prices.sum
end

def append(values, item)
  values + [item]
end

#: (Array[Integer]) -> Array[Integer]
def backwards(values)
  values.reverse
end

def contains(values, item)
  values.include?(item)
end

def count(values)
  values.length
end

def blank(values)
  values == []
end

#: (Array[Integer], Array[Integer]) -> Array[Integer]
def excluding(values, banned)
  values - banned
end

def excluding_zero(values)
  values - [0]
end

def shared(left, right)
  left & right
end

def combined(left, right)
  left | right
end

#: (Array[Integer], Integer) -> Array[Integer]
def minus_item(xs, m_item)
  xs - [m_item]
end

def extended_without(xs)
  (xs + [1]) - xs
end

def without_extended(xs)
  xs - (xs + [1])
end

def total_with(xs, start)
  xs.sum(start)
end

#: (Array[Integer], Integer, Integer) -> Integer
def element_or(xs, i, fallback)
  xs.fetch(i, fallback)
end

#: (Integer) -> Array[Integer]
def doubled_pair_list(x)
  [x, x + 1]
end

#: (Array[Integer]) -> Integer
def lowest_edge(xs)
  xs.fetch(-9223372036854775808, 7) + xs.fetch((-1), 0)
end

#: (Array[Integer]) -> Array[Integer]
def weighted(xs)
  xs.map.with_index { |x, i| x * i }
end

#: (Array[Integer]) -> Integer
def numbered_total(xs)
  xs.map.with_index(1) { |x, n| x * n }.sum
end

#: (Array[Integer]) -> Array[Integer]
def differences(xs)
  xs.each_cons(2).map { |a, b| b - a }
end

#: (Array[Integer]) -> bool
def ascending?(xs)
  xs.each_cons(2).all? { |a, b| a <= b }
end

#: (Array[Integer]) -> Integer
def rises(xs)
  xs.each_cons(2).count { |a, b| b > a }
end

#: (Array[Integer]) -> Integer
def spread(xs)
  gains, losses = xs.partition { |x| x >= 0 }
  gains.sum - losses.sum
end

#: (Array[Integer], Integer) -> [Integer, Integer]
def split_counts(xs, limit)
  small, large = xs.partition { |x| x < limit }
  [small.size, large.size]
end

#: (Array[Integer]) -> Integer
def kept_total(xs)
  xs, rest = xs.partition { |x| x > 0 }
  xs, small = xs.partition { |x| x > 5 }
  xs.sum + small.size - rest.size
end

#: (Array[Integer], Array[Integer]) -> Integer
def dot(xs, ys)
  if xs.size == ys.size
    xs.zip(ys).sum { |a, b| a * b }
  else
    0
  end
end

#: (Array[Integer], Array[Integer]) -> Array[Integer]
def pairwise_sums(xs, ys)
  xs.size == ys.size ? xs.zip(ys).map { |a, b| a + b } : []
end

#: (Array[Integer], Array[Integer]) -> bool
def dominates?(xs, ys)
  xs.size == ys.size && xs.zip(ys).all? { |a, b| a >= b }
end

#: (Array[Integer], Array[Integer]) -> Integer
def gap(xs, ys)
  return -1 if xs.size != ys.size
  xs.zip(ys).sum { |a, b| (a - b).abs }
end

#: (Array[Integer], Array[Integer]) -> Array[Integer]
def products(xs, ys)
  return [] unless xs.size == ys.size
  xs.zip(ys).map { |a, b| a * b }
end

#: (Array[Integer], Array[Integer]) -> Integer
def agreements(xs, ys)
  xs.size != ys.size || xs.empty? ? 0 : xs.zip(ys).count { |a, b| a == b }
end

#: (Array[Integer], Array[Integer]) -> Integer
def zipped_count(xs, ys)
  return 0 unless xs.size == ys.size
  xs.zip(ys).to_a.size
end

#: (Integer) -> Integer
def square_sum(n)
  (1..n).sum { |i| i * i }
end

#: (Integer, Integer) -> Array[Integer]
def instalments(principal, months)
  (1..months).map { |i| principal * i / 12 }
end

#: (Integer) -> Array[Integer]
def even_steps(n)
  n.times.map { |i| i * 2 }
end

#: (Integer, Integer) -> Integer
def total_between(a, b)
  a.upto(b).sum
end

#: (Integer) -> Array[Integer]
def below(n)
  (0...n).to_a
end

#: (Integer, Integer) -> Integer
def even_count(a, b)
  (a..b).count { |i| i % 2 == 0 }
end

#: (Array[Integer]) -> Array[Integer]
def mirrored(xs)
  xs.flat_map { |x| x > 0 ? [x, -x] : [] }
end

#: (Array[Integer]) -> Array[Integer]
def doubled_items(xs)
  xs.collect_concat { |x| [x, x] }
end

#: (Array[Integer]) -> Array[Integer]
def products_with_all(xs)
  xs.flat_map { |x| xs.map { |y| x * y } }
end

#: (Integer) -> Array[Integer]
def triangle(n)
  (1..n).flat_map { |i| (1..i).map { |j| i * j } }
end

#: (Integer) -> Array[Integer]
def repeated_steps(n)
  n.times.collect_concat { |i| [i, i] }
end

#: (Array[Integer]) -> Array[Integer]
def indexed_products(xs)
  xs.each_with_index.map { |x, i| x * i }
end

#: (Array[Integer]) -> Array[Integer]
def indexed_gaps(xs)
  xs.each_with_index.map { |x, i| x - i }
end

#: (Array[Integer]) -> Integer
def indexed_total(xs)
  xs.each_with_index.map { |x, i| x + i }.sum
end

#: (Array[Integer], Integer) -> Array[Integer]
def with_item(xs, x)
  all = xs + []
  all << x
  all
end

#: (Integer) -> Array[Integer]
def countdown_list(n)
  out = []
  n.times { |i| out << n - i }
  out
end
