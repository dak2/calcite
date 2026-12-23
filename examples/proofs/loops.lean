import Rules

open Rules

theorem triangle_four : triangle 4 = 10 := by
  decide +kernel

theorem stride_sum_empty : stride_sum 0 = 0 := by
  decide +kernel

theorem times_total_five : times_total 5 = 10 := by
  decide +kernel

theorem range_sum_empty : range_sum 3 2 = 0 := by
  decide +kernel

theorem countdown_total_four : countdown_total 4 = 10 := by
  decide +kernel
