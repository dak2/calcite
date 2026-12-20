import Rules

open Rules

theorem tier_nonnegative (x : Int) : tier x ≥ 0 := by
  simp [tier] at * <;> grind

theorem first_match : tier 3 = 10 := by
  simp [tier] at * <;> grind

theorem urgent_priority (x : Int) : Rules.priority x true = 1 := by
  simp [Rules.priority] at * <;> grind
