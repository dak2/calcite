#: (String, String) -> String
# ensures: result.length == prefix.size + label.length
def join_label(prefix, label)
  prefix + label
end

#: (String) -> String
# ensures: !result.empty?
def display_label(label)
  label.empty? ? "guest" : label
end

#: (String, String) -> bool
def matching_edge(text, part)
  text.start_with?(part) || text.end_with?(part)
end

#: (String, String) -> bool
def contains_text(text, part)
  text.include?(part)
end

#: (String) -> String
def quote(text)
  "\"café\\\n" + text + "\""
end

#: (String) -> Integer
def characters(text)
  text.size
end
