import Rules

open Rules

theorem clamp_bounds (x : Int) : 0 ≤ clamp_score x ∧ clamp_score x ≤ 100 := by
  simp [clamp_score] <;> grind
