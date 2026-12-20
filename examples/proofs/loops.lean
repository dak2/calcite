import Rules

open Rules

theorem triangle_four : triangle 4 = 10 := by
  decide +kernel

theorem stride_sum_empty : stride_sum 0 = 0 := by
  decide +kernel
