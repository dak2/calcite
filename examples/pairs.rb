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

def halve_pair(pair, n)
  while n > 0
    pair = n.divmod(2)
    n -= 1
  end
  pair
end

def wrapped(a, b)
  ([a, b])
end

def choose(flag, a, b)
  flag > 0 ? [a, b] : [b, a]
end

def pick(flag, pair)
  swap(flag > 0 ? [flag, flag] : pair)
end

def climb(n)
  return [0, 0] if n <= 0
  steps, total = climb(n - 1)
  [steps + 1, total + n]
end

def chain(x, y)
  return 0 if y == 0
  x, y = x.divmod(y)
  x + y
end

def depth(n)
  return 0 if n <= 0
  q, r = depth(n - 1).divmod(2)
  q + r + 1
end

def invoice_total(lines)
  lines.sum { |price, qty| price * qty }
end

def line_totals(lines)
  lines.map { |line| line[0] * line[1] }
end

def priced_lines(lines, minimum)
  lines.count { |price, qty| price * qty >= minimum }
end

def all_stocked?(lines)
  lines.all? { |_price, qty| qty > 0 }
end

def discounted(lines, amount)
  lines.map { |price, qty| [price - amount, qty] }
end

def priced_positions(prices)
  prices.map.with_index { |price, i| [i, price] }
end

def paired_up(xs)
  xs.map { |x| [x, x * 2] }
end

def same_lines(lines)
  lines
end

def discounted_total(lines, amount)
  discounted(lines, amount).sum { |price, qty| price * qty }
end

def stocked_lines(lines)
  lines.select { |_price, qty| qty > 0 }
end

def line_count(lines)
  lines.size
end

def any_lines?(lines)
  !lines.empty?
end

def costly_total(lines, limit)
  lines.reject { |price, _qty| price < limit }.sum { |price, qty| price * qty }
end

def reversed_lines(lines)
  lines.reverse
end

def first_price(lines)
  lines.empty? ? 0 : lines.first[0]
end

def last_total(lines)
  lines.empty? ? 0 : lines.last[0] * lines.last[1]
end

def line_at(lines, i)
  return [0, 0] if i < 0 || i >= lines.size
  lines[i]
end

def head_price(lines)
  lines.any? ? lines.first[0] : 0
end

def priciest_line(lines)
  lines.max_by { |price, qty| price * qty }
end

def cheapest_line(lines)
  lines.min_by { |price, _qty| price }
end

def first_stocked(lines)
  lines.find { |_price, qty| qty > 0 }
end

def priciest_price(lines)
  line = lines.max_by { |price, qty| price * qty }
  line.nil? ? 0 : line[0]
end

def stocked_price(lines)
  line = lines.detect { |pair| pair[1] > 0 }
  line.nil? ? -1 : line[0] * line[1]
end

def maybe_line(price, qty)
  qty > 0 ? [price, qty] : nil
end

def line_price(line)
  line.nil? ? 0 : line[0]
end

def neighbours(xs)
  xs.each_cons(2).to_a
end

def steps(xs)
  xs.each_cons(2).map { |a, b| [a, b - a] }
end
