import Rules

open Rules

theorem join_length (a b : String) : (join_label a b).length = a.length + b.length := by
  simp [join_label] at * <;> grind

theorem display_nonempty (s : String) : (display_label s).isEmpty = false := by
  simp [display_label] at * <;> grind
