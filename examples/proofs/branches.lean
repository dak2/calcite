import Rules

open Rules

theorem adjust_nonnegative (x : Int) (b : Bool) : adjust x b ≥ 0 := by
  simp [adjust] at * <;> grind

theorem scaled_distance (x : Int) : scaled x = (if x < 0 then -x else x) * 2 := by
  simp [scaled] at * <;> grind
