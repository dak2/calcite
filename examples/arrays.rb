def total(prices)
  prices.empty? ? 0 : prices.sum
end

def append(values, item)
  values + [item]
end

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
