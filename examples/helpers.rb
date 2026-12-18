#: (Integer, bool) -> Integer
# ensures: result == 0 || result == 500
# ensures: !free?(total, member) || result == 0
def delivery(total, member)
  free?(total, member) ? 0 : 500
end

#: (Integer, bool) -> bool
def free?(total, member)
  member || qualified?(total)
end

#: (Integer) -> bool
def qualified?(total)
  total >= 5000
end
