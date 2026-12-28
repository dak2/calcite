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

#: (Array[String]) -> String
def dashed(codes)
  codes.select { |s| !s.empty? }.join("-")
end

#: (Array[String]) -> Integer
def total_chars(names)
  names.map { |s| s.size }.sum
end

#: (Array[String]) -> Array[String]
def shout(names)
  names.map { |s| s + "!" }
end

#: (Array[String], Integer) -> Array[String]
def pick(names, n)
  n > 0 ? names : []
end

#: (Array[String]) -> String
def glued(names)
  names.reject { |s| s.size > 2 }.join
end

#: (Array[String]) -> bool
def any_blank?(names)
  names.any? { |s| s.empty? } && names.size > 1
end

#: (Array[String]) -> Integer
def short_count(names)
  names.count { |s| s.size < 2 }
end

#: (Array[String]) -> bool
def same_as_greeting?(names)
  names == ["hi", "there"] || names.empty?
end

#: (Array[String]) -> Integer
def words_after(names)
  names.size == 0 ? 0 : names.map { |s| s.size }.sum
end

#: (Array[String], Integer) -> Integer
def longer_than(names, n)
  return 0 if n < 0
  names.count { |n| n.size > 1 }
end

def bang(s)
  s + "!"
end

#: (Array[String]) -> Array[String]
def banged(ws)
  ws.map { |s| bang(s) }
end

#: (Array[String]) -> bool
def listed?(ws)
  ws.any?
end

#: (Array[String]) -> bool
def unlisted?(ws)
  ws == [] || ws != ["x"]
end

#: (Integer) -> Array[String]
def staged(n)
  x = n + 1
  x > 5 ? [] : [x.to_s]
end

#: (Integer) -> Array[String]
def zero_or_none(n)
  n == 0 ? ["zero"] : (n > 0 ? [] : [])
end

#: (Integer) -> Array[String]
def assigned_names(n)
  names = n > 0 ? ["pos"] : []
  names
end

def greeting
  ["hi"]
end

#: (String) -> Array[String]
def split_commas(text)
  text.split(",")
end

#: (String) -> Array[String]
def split_ab(text)
  text.split("ab")
end

#: (String) -> Array[String]
def split_aab(text)
  text.split("aab")
end

#: (String) -> Array[String]
def split_dashes(text)
  text.split("--")
end

#: (String) -> Array[String]
def split_accent(text)
  text.split("é")
end

#: (String) -> Array[String]
def letters(text)
  text.chars
end

#: (String) -> String
def spaced(text)
  text.chars.join(" ")
end

#: (String) -> Integer
def field_count(text)
  text.split(",").reject { |s| s.empty? }.size
end

#: (String) -> bool
def has_letters?(text)
  text.chars.any?
end

#: (String) -> bool
def has_fields?(text)
  text.split(",").any?
end

#: (String) -> bool
def no_letters?(text)
  text.chars == []
end

#: (String) -> bool
def some_fields?(text)
  text.split(",") != []
end

#: (String) -> bool
def chars_empty_paren?(text)
  text.chars == ([])
end

#: (String) -> bool
def fields_single?(text)
  text.split(",") == [text]
end

#: (Array[String]) -> bool
def parenthesised_empty?(ws)
  ws == ([])
end

#: (Array[String], Integer) -> bool
def branch_empty?(ws, n)
  ws == (n > 0 ? [] : [])
end

#: (Array[String], Integer) -> bool
def single_item?(ws, n)
  ws == [n.to_s]
end

#: (Array[String]) -> Array[String]
def backwards(names)
  names.reverse
end

#: (Array[String]) -> bool
def palindromic?(names)
  names.reverse == names
end

#: (String) -> String
def flipped_path(path)
  path.split("/").reverse.join("/")
end

#: (String, String) -> bool
def same_chars?(left, right)
  left.chars == right.chars
end

#: (String) -> Array[String]
def split_bab(text)
  text.split("bab")
end

#: (Array[String], Integer) -> Array[String]
def emptied_after(names, n)
  kept = names
  n.times do |i|
    kept = i > 1 ? [] : kept
  end
  kept
end

#: (Array[String], Integer) -> Array[String]
def emptied_counted(names, n)
  kept = names
  n.times do
    kept = n > 1 ? [] : kept
  end
  kept
end

#: (Array[String]) -> Array[String]
def cleared(names)
  names = []
  names
end

#: (Array[String]) -> String
def first_name(names)
  names.empty? ? "" : names.first
end

#: (Array[String]) -> String
def last_name(names)
  names.size > 0 ? names.last : "none"
end

#: (Array[String], Integer) -> String
def name_at(names, i)
  i >= 0 && i < names.size ? names[i] : "?"
end

#: (Array[String]) -> String
def newest(names)
  !names.empty? ? names.reverse[0] : ""
end

#: (String) -> String
def last_field(text)
  fields = text.split(",")
  fields.empty? ? "" : fields.last
end

#: (Array[String]) -> Integer
def first_length(names)
  names.empty? ? 0 : names.first.size
end

#: (String, String) -> String
def pair_joined(a, b)
  names = [a, b]
  names.join("+")
end

#: (String, Integer) -> Integer
def mixed_size(s, n)
  [s, n.to_s, "z"].size
end

#: (Array[Integer]) -> String
def id_list(ids)
  ids.map { |id| id.to_s }.join(",")
end

#: (Array[Integer]) -> Array[String]
def labels(ids)
  ids.collect { |id| "id-#{id}" }
end

#: (Array[Integer]) -> Array[String]
def parity_names(ids)
  ids.map { |id| id.even? ? "even" : "odd" }
end

#: (Integer) -> String
def countdown_text(n)
  (1..n).map { |i| i.to_s }.join("-")
end

#: (Array[Integer]) -> Integer
def digit_count(ids)
  ids.map { |id| id.to_s }.size
end

#: (Array[String], String) -> Array[String]
def appended(names, name)
  names + [name]
end

#: (String, Integer) -> Array[String]
def repeated(name, count)
  names = []
  count.times { names = names + [name] }
  names
end

#: (Array[String], String) -> Array[String]
def with_name(names, name)
  all = names + []
  all << name
  all
end

#: (String, Integer) -> Array[String]
def pushed(name, count)
  names = []
  count.times { names << name }
  names
end

#: (Array[String]) -> Array[String]
def bracketed(names)
  list = ["["]
  list += names
  list << "]"
  list
end

#: (Array[String]) -> String
def concatenated(names)
  i = 0
  text = ""
  while i >= 0 && i < names.size
    text = text + names[i]
    i += 1
  end
  text
end

#: (Array[String], Integer) -> String
def name_or_unknown(names, i)
  names.fetch(i, "?")
end

#: (Array[String]) -> Array[String]
def top_two(names)
  names.first(2)
end

#: (Array[String]) -> Array[String]
def bottom_two(names)
  names.last(2)
end

#: (Array[String], Integer) -> Array[String]
def head_names(names, n)
  n >= 0 ? names.first(n) : []
end

#: (Array[String], Integer) -> Array[String]
def tail_names(names, n)
  n >= 0 ? names.last(n) : []
end

#: (Array[String], Array[Integer]) -> Integer
def total_chars_weighted(names, weights)
  if names.size == weights.size
    names.zip(weights).sum { |name, w| name.size * w }
  else
    0
  end
end

#: (Array[String], Array[Integer]) -> Array[Integer]
def name_scores(names, weights)
  names.size == weights.size ? names.zip(weights).map { |name, w| name.size + w } : []
end

#: (Array[String], Array[Integer]) -> Integer
def long_names_count(names, ages)
  names.size == ages.size ? names.zip(ages).count { |name, age| name.size > age } : 0
end

#: (Array[String], Array[Integer]) -> bool
def all_named_ages?(names, ages)
  names.size == ages.size && names.zip(ages).all? { |name, age| !name.empty? && age >= 0 }
end

#: (Array[String], Array[Integer]) -> bool
def some_named_age?(names, ages)
  names.size == ages.size && names.zip(ages).any? { |name, age| name == "bob" && age > 1 }
end

#: (Array[String], Array[Integer]) -> bool
def no_named_age?(names, ages)
  names.size == ages.size && names.zip(ages).none? { |name, age| name.empty? || age < 0 }
end

#: (Array[String], String) -> bool
def known_name?(names, name)
  names.include?(name)
end

#: (Array[String], String) -> Integer
def name_count(names, name)
  names.count(name)
end

#: (Array[String], String) -> Integer
def name_position(names, name)
  i = names.index(name)
  i.nil? ? -1 : i
end

#: (Array[String]) -> Array[String]
def after_first(names)
  names.drop(1)
end

#: (Array[String]) -> Array[String]
def first_three(names)
  names.take(3)
end

#: (Array[String], String) -> Integer
def name_slot(names, name)
  i = names.find_index(name)
  i.nil? ? -1 : i
end

#: (Array[String], Integer) -> Array[String]
def take_names(names, n)
  n >= 0 ? names.take(n) : []
end

#: (Array[String], Integer) -> Array[String]
def drop_names(names, n)
  n >= 0 ? names.drop(n) : []
end

#: (Array[String]) -> Array[String]
def sorted_names(names)
  names.sort
end

#: (Array[String]) -> Array[String]
def distinct_names(names)
  names.uniq
end

#: (Array[String]) -> String
def alphabetical_first(names)
  names.empty? ? "" : names.sort.first
end

#: (Array[String]) -> String
def distinct_first(names)
  names.empty? ? "" : names.uniq.first
end
