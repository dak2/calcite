import Rules

open Rules

theorem join_length (a b : String) : (join_label a b).length = a.length + b.length := by
  simp [join_label] at * <;> grind

theorem display_nonempty (s : String) : (display_label s).isEmpty = false := by
  simp [display_label] at * <;> grind

theorem before_m_example : before_m "alice" = true := by decide

theorem ordered_reflexive : ordered "ab" "ab" = true := by decide

theorem price_label_example : price_label "tea" 250 = "tea: 250" := by decide

theorem price_label_negative : price_label "gap" (-3) = "gap: -3" := by decide

theorem receipt_example : receipt "tea" (-250) = "tea: -250 (250)" := by decide

theorem plain_quote_example : plain_quote "x" = "<x>" := by decide
theorem backwards_text_example : backwards_text "abc" = "cba" := by decide

theorem compare_text_example : compare_text "a" "b" = -1 := by decide
