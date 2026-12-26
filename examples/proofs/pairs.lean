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
