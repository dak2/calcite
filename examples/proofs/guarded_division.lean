import Rules

open Rules

theorem average_empty (t : Int) : average t 0 = 0 := by
  simp [average]

theorem split_time_example : split_time 125 60 = 205 := by decide

theorem floor_pair_negative : floor_pair (-7) 2 = -4 - 1 := by decide
