import Rules

open Rules

theorem offset_length (xs : List Int) (x : Int) : (offset xs x).length = xs.length := by
  simp [offset] at * <;> grind

theorem empty_valid : valid [] = true := by
  simp [valid] at * <;> grind

theorem empty_not_overdue : overdue [] = false := by
  simp [overdue] at * <;> grind

theorem empty_first_eligible (m : Int) : first_eligible [] m = none := by
  simp [first_eligible]

theorem empty_first_overdue : first_overdue [] = none := by
  simp [first_overdue]

theorem empty_accumulate (seed : Int) : accumulate [] seed = seed := by
  simp [accumulate]

theorem accumulate_order : accumulate [1, 2, 3] 4 = 4123 := by
  decide

theorem empty_qualifying (f : Int) : qualifying [] f = 0 := by
  simp [qualifying]

theorem empty_weighted_total (r : Int) : weighted_total [] r = 0 := by
  simp [weighted_total]

theorem empty_smallest_or_zero : smallest_or_zero [] = 0 := by
  simp [smallest_or_zero]

theorem empty_range_width : range_width [] = 0 := by
  simp [range_width]

theorem empty_lowest : lowest [] = none := by
  simp [lowest]

theorem lowest_single (x : Int) : lowest [x] = some x := by
  simp [lowest]

theorem empty_affordable (b : Int) : affordable [] b = [] := by
  simp [affordable]

theorem empty_settled : settled [] = true := by
  simp [settled]

theorem affordable_single (x b : Int) (h : x ≤ b) (hz : x ≠ 0) : affordable [x] b = [x] := by
  simp [affordable, h, hz]

theorem empty_closest_to (t : Int) : closest_to [] t = none := by
  simp [closest_to]

theorem closest_to_single (x t : Int) : closest_to [x] t = some x := by
  simp [closest_to]

theorem leading_small_example : leading_small [1, 2, 9, 3] 5 = [1, 2] := by
  decide

theorem after_small_example : after_small [1, 2, 9, 3] 5 = [9, 3] := by
  decide

theorem occurrences_example : occurrences [1, 2, 1] 1 = 2 := by
  decide

theorem position_first : position [4, 7, 7] 7 = some 1 := by
  decide

theorem position_missing : position [4, 7] 5 = none := by
  decide

theorem first_big_example : first_big [1, 5, 9] 4 = some 1 := by
  decide

theorem first_big_missing : first_big [1, 2] 4 = none := by
  decide

theorem position_of_example : position_of [4, 7, 7] 7 = some 1 := by
  decide

theorem kept_example : kept [1, 5, 9] 4 = [5, 9] := by
  decide

theorem kept_all_example : kept_all [1, 5, 9] 4 = [5, 9] := by
  decide

theorem doubled_example : doubled [1, 2] = [2, 4] := by
  decide

theorem ascending_prices_example : ascending_prices [3, 1, 2] = [1, 2, 3] := by
  simp [ascending_prices, List.mergeSort]

theorem descending_prices_example : descending_prices [3, 1, 2] = [3, 2, 1] := by
  simp [descending_prices, List.mergeSort]
