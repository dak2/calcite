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
