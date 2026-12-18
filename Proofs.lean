import Rules

open Rules

theorem discount_nonnegative (p c : Int) : discounted p c ≥ 0 := by
  simp [discounted] at * <;> grind

theorem discount_bounded (p c : Int) (_hp : p ≥ 0) (_hc : c ≥ 0) : discounted p c ≤ p := by
  simp [discounted] at * <;> grind

theorem discount_exact (p c : Int) (_h : c < p) : discounted p c + c = p := by
  simp [discounted] at * <;> grind

theorem shipping_nonnegative (x : Int) (b : Bool) : shipping x b ≥ 0 := by
  simp [shipping] at * <;> grind

theorem members_ship_free (x : Int) : shipping x true = 0 := by
  simp [shipping] at * <;> grind

theorem checkout_nonnegative (p c : Int) (b : Bool) : checkout p c b ≥ 0 := by
  simp [checkout, discounted, shipping] at * <;> grind
