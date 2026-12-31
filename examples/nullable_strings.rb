def coupon_label(code)
  return "none" if code.nil?
  "coupon " + code
end

def non_empty(text)
  text.empty? ? nil : text
end

def first_name(names)
  names.first
end

def last_name_or(names, fallback)
  name = names.last
  name.nil? ? fallback : name
end

def blank?(code)
  code.nil? || code.empty?
end

def same_code?(a, b)
  a == b
end

def no_code?(code)
  code == nil
end

def code_or(code, other)
  code.nil? ? other : code
end

def code_length(code)
  code.nil? ? 0 : code.size
end

def known_name(names)
  names.empty? ? nil : names.first
end
