def rate(tier)
  {1 => 100, 2 => 80, 3 => 60}.fetch(tier, 0)
end

def known_tier?(tier)
  {1 => 100, 2 => 80, 3 => 60}.key?(tier)
end

def discount(tier, base)
  pct = {1 => 0, 2 => 5, 3 => 10}[tier]
  return base if pct.nil?
  base - base * pct / 100
end

def surcharge(tier, base)
  {1 => base, 2 => base * 2}.fetch(tier, 0)
end

def signed(k)
  {-1 => 5, 0 => 6}.fetch(k, 0)
end

def none_found(k)
  {}.fetch(k, 7)
end

def banded(tier, base)
  rates = {1 => 100, 2 => 80, 3 => 60}
  return 0 unless rates.key?(tier)
  base * rates.fetch(tier, 0) / 100
end

def margin(tier, cost)
  rates = {1 => cost * 2, 2 => cost + 5}
  hit = rates[tier]
  hit.nil? ? cost : hit - cost
end

def tiered_total(n)
  rates = {0 => 1, 1 => 3, 2 => 5}
  total = 0
  i = 0
  while i < n
    total += rates.fetch(i % 3, 0)
    i += 1
  end
  total
end
