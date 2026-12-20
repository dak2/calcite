import Rules

open Rules

theorem total_nonnegative (xs : List Int) (mode : String) : total xs mode ≥ 0 := by
  simp [total, tax, shipping] at * <;> grind

theorem tax_nonnegative (x : Int) (_h : x ≥ 0) : tax x ≥ 0 := by
  simp [tax] at * <;> grind

theorem shipping_nonnegative (x : Int) (mode : String) : shipping x mode ≥ 0 := by
  simp [shipping] at * <;> grind

theorem pickup_free (x : Int) : shipping x "pickup" = 0 := by
  simp [shipping] at * <;> grind
