#: (Array[Integer]) -> Integer
# ensures: !prices.empty? || result == 0
def total(prices)
  prices.empty? ? 0 : prices.sum
end

#: (Array[Integer], Integer) -> Array[Integer]
# ensures: result.size == values.length + 1
def append(values, item)
  values + [item]
end

#: (Array[Integer]) -> Array[Integer]
# ensures: result.reverse == values
def backwards(values)
  values.reverse
end

#: (Array[Integer], Integer) -> bool
def contains(values, item)
  values.include?(item)
end

#: (Array[Integer]) -> Integer
def count(values)
  values.length
end

#: (Array[Integer]) -> bool
def blank(values)
  values == []
end
