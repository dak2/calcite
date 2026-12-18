import Rules

open Rules

theorem active_iff (x : Int) (b : Bool) : active x b = (b && x != 0) := by
  simp [active] at * <;> grind

theorem magnitude_nonnegative (x : Int) : magnitude x ≥ 0 := by
  simp [magnitude] at * <;> grind
