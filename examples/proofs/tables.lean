import Rules

open Rules

theorem rate_unknown : rate 9 = 0 := by decide

theorem rate_known : rate 2 = 80 := by decide

theorem unknown_tier : known_tier? 0 = false := by decide

theorem discount_unknown (b : Int) : discount 9 b = b := by
  simp [discount]

theorem surcharge_doubles : surcharge 2 21 = 42 := by decide

theorem none_found_all (k : Int) : none_found k = 7 := by
  simp [none_found]

theorem banded_unknown (b : Int) : banded 9 b = 0 := by
  simp [banded]

theorem margin_unknown (c : Int) : margin 9 c = c := by
  simp [margin]

theorem tiered_total_three : tiered_total 3 = 9 := by
  decide +kernel
