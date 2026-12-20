def factorial(n)
  n <= 0 ? 1 : n * factorial(n - 1)
end

def sum_to(n)
  return 0 if n <= 0
  n + sum_to(n - 1)
end

def even_steps?(n)
  return true if n <= 0
  return false if n == 1
  even_steps?(n - 2)
end

def power(base, exp)
  exp <= 0 ? 1 : base * power(base, exp - 1)
end
