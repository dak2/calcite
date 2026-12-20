import Rules

open Rules

theorem sum_to_nonneg (n : Int) : 0 ≤ sum_to n := by
  induction n using sum_to.induct with
  | case1 n h => rw [sum_to]; simp [h]
  | case2 n h ih => rw [sum_to]; simp at h; simp; omega

theorem power_zero (b : Int) : power b 0 = 1 := by
  simp [power]
