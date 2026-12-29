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

theorem spread_example : spread [3, -1, 4, -5] = 13 := by decide

theorem split_counts_example : split_counts [1, 5, 2, 9] 3 = (2, 2) := by decide

theorem partition_lengths (xs : List Int) (limit : Int) :
    (List.filter (fun x => decide (x < limit)) xs).length + (List.filter (fun x => !decide (x < limit)) xs).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    by_cases h : x < limit <;> simp [List.filter, h] <;> omega

theorem split_counts_total (xs : List Int) (limit : Int) :
    (split_counts xs limit).1 + (split_counts xs limit).2 = Int.ofNat xs.length := by
  simp [split_counts]
  have := partition_lengths xs limit
  omega

theorem kept_total_example : kept_total [7, 3, -1, 9, 0] = 15 := by decide

theorem dot_example : dot [1, 2, 3] [4, 5, 6] = 32 := by decide
theorem dot_mismatch : dot [1, 2] [4] = 0 := by decide
theorem pairwise_sums_example : pairwise_sums [1, 2] [10, 20] = [11, 22] := by decide
theorem dominates_example : dominates? [3, 5] [3, 4] = true := by decide

theorem pairwise_sums_length (xs ys : List Int) (h : xs.length = ys.length) :
    (pairwise_sums xs ys).length = xs.length := by
  simp [pairwise_sums, h]

theorem gap_example : gap [1, 5] [4, 2] = 6 := by decide
theorem products_example : products [2, 3] [4, 5] = [8, 15] := by decide

theorem agreements_example : agreements [1, 2, 3] [1, 0, 3] = 2 := by decide
theorem zipped_count_example : zipped_count [1, 2] [3, 4] = 2 := by decide

theorem square_sum_example : square_sum 3 = 14 := by decide
theorem square_sum_empty : square_sum 0 = 0 := by decide
theorem instalments_example : instalments 120 3 = [10, 20, 30] := by decide
theorem even_steps_example : even_steps 3 = [0, 2, 4] := by decide
theorem total_between_descending : total_between 5 2 = 0 := by decide
theorem below_example : below 3 = [0, 1, 2] := by decide
theorem even_count_example : even_count (-2) 5 = 4 := by decide

theorem below_length (n : Int) : (below n).length = n.toNat := by
  simp [below]

theorem mirrored_example : mirrored [3, -1, 2] = [3, -3, 2, -2] := by decide
theorem doubled_items_example : doubled_items [1, 2, 1] = [1, 1, 2, 2, 1, 1] := by decide
theorem products_with_all_example : products_with_all [2, 3] = [4, 6, 6, 9] := by decide

theorem mirrored_length (xs : List Int) : (mirrored xs).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [mirrored]
  | cons x t ih =>
    simp [mirrored] at *
    split <;> simp <;> omega

theorem triangle_example : triangle 3 = [1, 2, 4, 3, 6, 9] := by decide
theorem triangle_empty : triangle 0 = [] := by decide
theorem repeated_steps_example : repeated_steps 3 = [0, 0, 1, 1, 2, 2] := by decide

theorem indexed_products_example : indexed_products [5, 6, 7] = [0, 6, 14] := by decide
theorem indexed_gaps_example : indexed_gaps [5, 6, 7] = [5, 5, 5] := by decide
theorem indexed_total_example : indexed_total [5, 6, 7] = 21 := by decide

theorem with_item_length (xs : List Int) (x : Int) : (with_item xs x).length = xs.length + 1 := by
  simp [with_item]
