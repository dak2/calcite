import Rules

open Rules

theorem swap_twice (p : Int × Int) : swap (swap p) = p := by
  simp [swap]

theorem add_pairs_comm (p q : Int × Int) : add_pairs p q = add_pairs q p := by
  simp [add_pairs, Int.add_comm]

theorem split_amount_example : split_amount 17 5 = (3, 2) := by decide

theorem split_amount_negative : split_amount (-7) 2 = (-4, 1) := by decide

theorem ordered_example : ordered 5 2 = (2, 5) := by
  simp [ordered]

theorem depth_zero : depth 0 = 0 := by
  simp [depth]

theorem invoice_total_example : invoice_total [(3, 4), (2, 5)] = 22 := by decide

theorem invoice_total_empty : invoice_total [] = 0 := by decide

theorem discounted_length (lines : List (Int × Int)) (amount : Int) :
    (discounted lines amount).length = lines.length := by
  simp [discounted]

theorem discounted_example : discounted [(10, 2), (5, 1)] 3 = [(7, 2), (2, 1)] := by decide

theorem stocked_lines_length (lines : List (Int × Int)) :
    (stocked_lines lines).length ≤ lines.length := by
  simp [stocked_lines]
  exact List.length_filter_le _ _

theorem stocked_lines_example : stocked_lines [(3, 0), (4, 2)] = [(4, 2)] := by decide

theorem reversed_twice (lines : List (Int × Int)) : reversed_lines (reversed_lines lines) = lines := by
  simp [reversed_lines]

theorem discounted_keeps_quantities (lines : List (Int × Int)) (amount : Int) :
    (discounted lines amount).map Prod.snd = lines.map Prod.snd := by
  simp [discounted, Function.comp_def]

theorem discounted_lowers_prices (lines : List (Int × Int)) (amount : Int) :
    (discounted lines amount).map Prod.fst = lines.map (fun line => line.1 - amount) := by
  simp [discounted, Function.comp_def]

theorem line_at_example : line_at [(3, 4), (5, 6)] 1 = (5, 6) := by decide

theorem priciest_line_empty : priciest_line [] = none := by decide

theorem priciest_line_tie : priciest_line [(2, 3), (3, 2)] = some (2, 3) := by decide

theorem first_stocked_example : first_stocked [(1, 0), (4, 2), (5, 6)] = some (4, 2) := by decide

theorem neighbours_example : neighbours [1, 2, 3] = [(1, 2), (2, 3)] := by decide

theorem neighbours_single : neighbours [4] = [] := by decide

theorem entry_name_example : entry_name ("bob", 3) = "bob" := by decide
theorem entry_age_example : entry_age ("bob", 3) = 3 := by decide
theorem entry_label_example : entry_label ("bob", 3) = "bob: 3" := by decide
theorem name_pair_swap_example : name_pair_swap ("a", "b") = ("b", "a") := by decide
theorem roster_example : roster ["a", "b"] [1, 2] = [("a", 1), ("b", 2)] := by decide
theorem roster_mismatch : roster ["a"] [] = [] := by decide
theorem roster_size_example : roster_size ["a", "b"] [1, 2] = 2 := by decide
theorem roster_total_example : roster_total [("ab", 3), ("c", 4)] = 10 := by decide
theorem first_entry_name_example : first_entry_name [("a", 1), ("b", 2)] = "a" := by decide
theorem last_entry_age_example : last_entry_age [("a", 1), ("b", 2)] = 2 := by decide
theorem entry_name_at_example : entry_name_at [("a", 1), ("b", 2)] 1 = "b" := by decide
theorem entry_name_at_missing : entry_name_at [("a", 1)] 3 = "?" := by decide
theorem eldest_example : eldest [("a", 1), ("b", 5), ("c", 5)] = some ("b", 5) := by decide
theorem eldest_name_empty : eldest_name [] = "" := by decide
theorem adults_example : adults [("a", 17), ("b", 18)] = [("b", 18)] := by decide

theorem kept_entry_example : kept_entry ("a", 1) 3 = ("a", 1) := by
  decide +kernel

theorem youngest_entry_example : youngest_entry ["a", "b", "c"] [30, 17, 17] = some ("b", 17) := by decide
theorem first_minor_example : first_minor ["a", "b"] [30, 17] = some ("b", 17) := by decide
theorem first_minor_none : first_minor ["a"] [30] = none := by decide
theorem non_adults_example : non_adults ["a", "b"] [30, 17] = [("b", 17)] := by decide
theorem adult_count_example : adult_count ["a", "b"] [30, 17] = 1 := by decide

theorem same_names_example : same_names ["a", "b"] ["a", "c"] = 1 := by decide
theorem longer_than_partner_example : longer_than_partner ["ab", "c"] ["a", "cc"] = 1 := by decide
theorem paired_names_example : paired_names ["a", "b"] ["c", "d"] = [("a", "c"), ("b", "d")] := by decide
theorem paired_names_mismatch : paired_names ["a"] [] = [] := by decide
theorem all_alike_example : all_alike? ["a", "b"] ["a", "b"] = true := by decide
theorem shortest_pair_example : shortest_pair ["ab", "c", "d"] ["x", "yz", "w"] = some ("d", "w") := by decide
theorem first_other_example : first_other [("a", "b")] = "b" := by decide

theorem longest_pair_example : longest_pair ["ab", "c", "de"] ["x", "yz", "w"] = some ("ab", "x") := by decide

theorem first_alphabetical_example : first_alphabetical ["bob", "amy", "cy"] [1, 2, 3] = some ("amy", 2) := by decide
theorem last_alphabetical_example : last_alphabetical ["bob", "amy", "cy"] [1, 2, 3] = some ("cy", 3) := by decide
theorem alphabetical_tie_keeps_first : first_alphabetical ["a", "a"] [1, 2] = some ("a", 1) := by decide
theorem alphabetical_empty : first_alphabetical [] [] = none := by decide
