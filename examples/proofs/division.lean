import Rules

open Rules

theorem quotient_lower (x : Int) : quotient x * 3 ≤ x := by
  simp [quotient] at * <;> grind

theorem quotient_upper (x : Int) : x < (quotient x + 1) * 3 := by
  simp [quotient] at * <;> grind

theorem remainder_bounds (x : Int) : 0 ≤ remainder x ∧ remainder x < 3 := by
  simp [remainder] at * <;> grind

theorem negative_quotient_bound (x : Int) : negative_quotient x * -3 ≥ x := by
  simp [negative_quotient] at * <;> grind

theorem negative_remainder_bounds (x : Int) : -3 < negative_remainder x ∧ negative_remainder x ≤ 0 := by
  simp [negative_remainder] at * <;> grind

theorem parity_correct (x : Int) : parity x = !(x % 2 == 1) := by
  simp [parity] at * <;> grind
