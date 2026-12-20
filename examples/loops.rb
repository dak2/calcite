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
