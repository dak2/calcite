#: (Integer) -> Integer
def tier(x)
  case x
  when 0, 1
    0
  when 2..3
    10
  when 3...6
    fee = 10
    fee * 2
  else
    30
  end
end

#: (Integer, bool) -> Integer
def priority(age, urgent)
  case
  when urgent, age > 0
    1
  else
    0
  end
end
