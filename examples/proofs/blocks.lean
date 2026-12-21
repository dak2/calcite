import Rules

open Rules

theorem offset_length (xs : List Int) (x : Int) : (offset xs x).length = xs.length := by
  simp [offset] at * <;> grind

theorem empty_valid : valid [] = true := by
  simp [valid] at * <;> grind

theorem empty_not_overdue : overdue [] = false := by
  simp [overdue] at * <;> grind

theorem empty_first_eligible (m : Int) : first_eligible [] m = none := by
  simp [first_eligible]

theorem empty_first_overdue : first_overdue [] = none := by
  simp [first_overdue]

theorem empty_accumulate (seed : Int) : accumulate [] seed = seed := by
  simp [accumulate]

theorem accumulate_order : accumulate [1, 2, 3] 4 = 4123 := by
  decide

theorem empty_qualifying (f : Int) : qualifying [] f = 0 := by
  simp [qualifying]

theorem empty_weighted_total (r : Int) : weighted_total [] r = 0 := by
  simp [weighted_total]
