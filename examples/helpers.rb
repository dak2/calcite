def delivery(total, member)
  free?(total, member) ? 0 : 500
end

def free?(total, member)
  member || qualified?(total)
end

def qualified?(total)
  total >= 5000
end
