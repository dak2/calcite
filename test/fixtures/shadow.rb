def min(x, y)
  x + y + 1
end

def max(x, y)
  x - y
end

def clamp_score(x)
  [[x, 0].max, 100].min
end
