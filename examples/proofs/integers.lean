import Rules

open Rules

theorem net_nonnegative (p c : Int) : net p c ≥ 0 := by
  simp [net] at * <;> grind

theorem net_equivalent (p c : Int) : net p c = (if p < c then 0 else p - c) := by
  simp [net] at * <;> grind

theorem cap_bounded (x limit : Int) : cap x limit ≤ limit := by
  simp [cap] at * <;> grind

theorem distance_nonnegative (x : Int) : distance x ≥ 0 := by
  simp [distance] at * <;> grind

theorem sign_zero (x : Int) : sign x = 0 ↔ x = 0 := by
  simp [sign] at * <;> grind

theorem bounded_range (x : Int) : 0 ≤ bounded x ∧ bounded x ≤ 100 := by
  simp [bounded, Min.min, Max.max] at * <;> grind

theorem in_band_empty (x : Int) : in_band x 5 4 = false := by
  simp [in_band] at * <;> grind

theorem square_negative : square (-3) = 9 := by
  decide

theorem next_after_gt (x : Int) : next_after x = x + 1 := by
  simp [next_after] at * <;> grind

theorem compound_zero : compound 0 = 1 := by
  decide

theorem common_step_example : common_step 12 (-18) = 6 := by decide

theorem shared_cycle_example : shared_cycle 4 6 = 12 := by decide

theorem ordering_less : ordering 1 2 = -1 := by decide

theorem ordering_equal : ordering 3 3 = 0 := by decide

theorem ordering_greater : ordering 5 (-5) = 1 := by decide
