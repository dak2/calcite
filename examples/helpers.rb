def delivery(total, member)
  free?(total, member) ? 0 : 500
end

def free?(total, member)
  member || qualified?(total)
end

def qualified?(total)
  total >= 5000
end

def each_cons(n)
  n + 1
end

def next_window(n)
  each_cons(n)
end
