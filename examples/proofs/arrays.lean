import Rules

open Rules

theorem empty_total : total [] = 0 := by
  simp [total] at * <;> grind

theorem append_length (xs : List Int) (x : Int) : (Rules.append xs x).length = xs.length + 1 := by
  simp [Rules.append] at * <;> grind

theorem reverse_twice (xs : List Int) : (backwards xs).reverse = xs := by
  simp [backwards] at * <;> grind

theorem excluding_removes_all : Rules.excluding [1, 2, 1, 3] [1] = [2, 3] := by
  decide

theorem shared_order : Rules.shared [3, 1, 3, 2] [2, 3] = [3, 2] := by
  decide

theorem combined_order : Rules.combined [1, 2] [2, 3, 1] = [1, 2, 3] := by
  decide

theorem total_with_example : total_with [1, 2, 3] 10 = 16 := by
  decide

theorem element_or_end : element_or [1, 2, 3] (-1) 0 = 3 := by decide

theorem element_or_missing : element_or [1, 2, 3] 5 9 = 9 := by decide

theorem element_or_before_start : element_or [1, 2, 3] (-4) 9 = 9 := by decide

theorem doubled_pair_list_example : doubled_pair_list 3 = [3, 4] := by decide

theorem lowest_edge_example : lowest_edge [1, 2, 3] = 10 := by decide

theorem weighted_example : weighted [5, 6, 7] = [0, 6, 14] := by decide

theorem numbered_total_example : numbered_total [5, 6, 7] = 38 := by decide

theorem differences_example : differences [1, 4, 9, 16] = [3, 5, 7] := by decide

theorem differences_short : differences [7] = [] := by decide

theorem ascending_example : ascending? [1, 2, 2, 5] = true := by decide
