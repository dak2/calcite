import Rules

open Rules

theorem offset_length (xs : List Int) (x : Int) : (offset xs x).length = xs.length := by
  simp [offset] at * <;> grind

theorem empty_valid : valid [] = true := by
  simp [valid] at * <;> grind

theorem empty_not_overdue : overdue [] = false := by
  simp [overdue] at * <;> grind
