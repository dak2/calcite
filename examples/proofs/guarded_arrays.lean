import Rules

open Rules

theorem element_out_of_range : element [10, 20] 2 = 0 := by decide

theorem uniq_keeps_first : distinct [2, 1, 2, 3, 1] = [2, 1, 3] := by decide

theorem head_two_short : head_two [5] = [5] := by decide

theorem skip_total_negative (xs : List Int) : skip_total xs (-1) = 0 := by
  simp [skip_total]

theorem tail_two_short : tail_two [5] = [5] := by decide

theorem tail_two_long : tail_two [1, 2, 3] = [2, 3] := by decide

theorem tail_n_zero (xs : List Int) : tail_n xs 0 = [] := by
  simp [tail_n]

theorem next_in_line_example : next_in_line [1, 2, 3] = [2, 3, 1] := by decide

theorem spin_example : spin [1, 2, 3] 4 = [2, 3, 1] := by decide

theorem repeated_example : repeated [1, 2] 2 = [1, 2, 1, 2] := by decide

theorem echoed_example : echoed "ab" 2 = "abab" := by decide

theorem tripled_empty : tripled [] = [] := by decide

theorem cheapest_example : cheapest [3, 1, 2, 1] 2 = [1, 1] := by simp [cheapest, priciest, List.mergeSort]

theorem priciest_example : priciest [3, 1, 2, 3] 2 = [3, 3] := by simp [cheapest, priciest, List.mergeSort]

theorem largest_plus_one_example : largest_plus_one [3, 9, 4] = 10 := by
  simp [largest_plus_one, List.mergeSort]
