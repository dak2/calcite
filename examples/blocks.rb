def offset(values, delta)
  values.map { |x| x + delta }
end

def subtotal(prices, coupon)
  prices.select { |p| p > coupon }.map { |p| p - coupon }.sum
end

def valid(values)
  values.all? { |x| x >= 0 }
end

def overdue(balances)
  balances.any? { |x| x.negative? }
end

def first_eligible(prices, minimum)
  prices.find { |price| price >= minimum }
end

def first_overdue(balances)
  balances.detect { |x| x.negative? }
end

def discount_for(prices, minimum)
  hit = prices.find { |price| price >= minimum }
  return 0 if hit.nil?
  hit / 2
end

def accumulate(xs, seed)
  xs.reduce(seed) { |acc, x| acc * 10 + x }
end

def adjusted_total(xs, delta)
  xs.inject(0) { |acc, x| acc + x + delta }
end

def scaled_sum(xs, d)
  return 0 if d.zero?
  xs.reduce(6 / d) { |d, x| d + x } + 6 / d
end

def qualifying(xs, floor)
  xs.count { |x| x >= floor }
end

def weighted_total(xs, rate)
  xs.sum { |x| x * rate }
end

def smallest_or_zero(xs)
  low = xs.min
  low.nil? ? 0 : low
end

def largest_or_zero(xs)
  high = xs.max
  return 0 if high.nil?
  high
end

def range_width(xs)
  low = xs.min
  high = xs.max
  return 0 if low.nil? || high.nil?
  high - low
end

def lowest(xs)
  xs.min
end

def highest(xs)
  xs.max
end

def affordable(prices, budget)
  prices.reject { |price| price > budget || price.zero? }
end

def settled(balances)
  balances.none? { |x| x.negative? }
end

def closest_to(xs, target)
  xs.min_by { |x| (x - target).abs }
end

def priciest_after_tax(xs, rate)
  xs.max_by { |x| x * rate }
end

def leading_small(xs, limit)
  xs.take_while { |x| x < limit }
end

def after_small(xs, limit)
  xs.drop_while { |x| x < limit }
end

def occurrences(xs, m_item)
  xs.count(m_item)
end

def position(xs, m_item)
  xs.index(m_item)
end

def first_big(prices, minimum)
  prices.find_index { |price| price >= minimum }
end

def first_at(prices, minimum)
  prices.index { |price| price >= minimum }
end

def position_of(xs, m_item)
  xs.find_index(m_item)
end

def kept(xs, floor)
  xs.filter { |x| x >= floor }
end

def kept_all(xs, floor)
  xs.find_all { |x| x >= floor }
end

def doubled(xs)
  xs.collect { |x| x * 2 }
end

def ascending_prices(prices)
  prices.sort { |a, b| a <=> b }
end

def descending_prices(prices)
  prices.sort { |a, b| b <=> a }
end
