import Rules

open Rules

theorem empty_total : total [] = 0 := by
  simp [total] at * <;> grind

theorem append_length (xs : List Int) (x : Int) : (Rules.append xs x).length = xs.length + 1 := by
  simp [Rules.append] at * <;> grind

theorem reverse_twice (xs : List Int) : (backwards xs).reverse = xs := by
  simp [backwards] at * <;> grind
