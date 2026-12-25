def join_label(prefix, label)
  prefix + label
end

def display_label(label)
  label.empty? ? "guest" : label
end

def matching_edge(text, part)
  text.start_with?(part) || text.end_with?(part)
end

def contains_text(text, part)
  text.include?(part)
end

def quote(text)
  "\"café\\\n" + text + "\""
end

def characters(text)
  text.size
end

def before_m(name)
  name < "m"
end

def ordered(left, right)
  left <= right
end

def after_m(name)
  name > "m"
end

def at_least(name, floor)
  name >= floor
end

def price_label(name, cents)
  name + ": " + cents.to_s
end

def digits(n)
  n.to_s.length
end

def receipt(name, cents)
  "#{name}: #{cents} (#{cents.abs})"
end

def plain_quote(text)
  "<#{text}>"
end

def empty_text
  "#{"a"}#{"b"}"
end

def backwards_text(text)
  text.reverse
end

def compare_text(a, b)
  a <=> b
end
