def triangle(n)
  total = 0
  i = 1
  while i <= n
    total += i
    i += 1
  end
  total
end

def countdown_product(n)
  product = 1
  k = n
  while k > 0
    product *= k
    k -= 1
  end
  product
end

def stride_sum(limit)
  sum = 0
  x = 0
  while x < limit
    sum += x
    x += 3
  end
  sum
end

def double(x)
  x * 2
end

def doubled_total(n)
  total = 1
  i = 0
  while i < n
    total = double(total)
    i += 1
  end
  total
end

def doubled_total_loop1(n)
  n + 1
end

def first_steps(n)
  i = 0
  while n > 0 && i < n
    i += 1
  end
  i
end

def grouped_steps(n)
  i = 0
  while (i < n) && (n > 0)
    i += 1
  end
  i
end

def times_total(n)
  total = 0
  n.times { |i| total += i }
  total
end

def stride_cost(count, unit)
  cost = 0
  count.times do
    cost += unit
    cost *= 1
  end
  cost
end

def range_sum(low, high)
  total = 0
  low.upto(high) { |i| total += i * i }
  total
end

def countdown_total(start)
  total = 0
  start.downto(1) { |i| total += i }
  total
end

def shadow_total(n)
  i = 100
  total = 0
  n.times { |i| total += i }
  total + i
end

def two_passes(n)
  total = 0
  n.times { |i| total += i }
  n.times { |j| total += j * 2 }
  total
end
