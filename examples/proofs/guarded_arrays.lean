import Rules

open Rules

theorem element_out_of_range : element [10, 20] 2 = 0 := by decide

theorem uniq_keeps_first : distinct [2, 1, 2, 3, 1] = [2, 1, 3] := by decide

theorem head_two_short : head_two [5] = [5] := by decide

theorem skip_total_negative (xs : List Int) : skip_total xs (-1) = 0 := by
  simp [skip_total]
