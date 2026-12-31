import Rules

open Rules

theorem none_has_no_coupon : coupon_label none = "none" := by decide

theorem some_has_coupon : coupon_label (some "x") = "coupon x" := by decide

theorem empty_text_is_nil : non_empty "" = none := by decide

theorem empty_code_is_not_nil : no_code? (some "") = false := by decide

theorem blank_both_ways : blank? none = true ∧ blank? (some "") = true ∧ blank? (some "a") = false := by decide

theorem first_name_empty : first_name [] = none := by decide

theorem first_name_some : first_name ["a", "b"] = some "a" := by decide

theorem last_name_or_empty (d : String) : last_name_or [] d = d := by simp [last_name_or]

theorem same_code_none : same_code? none none = true := by decide

theorem code_or_keeps_empty : code_or (some "") (some "z") = some "" := by decide

theorem code_length_none : code_length none = 0 := by decide

theorem same_code_none_some (s : String) : same_code? none (some s) = false := by simp [same_code?]
