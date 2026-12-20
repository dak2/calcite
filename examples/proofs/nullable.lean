import Rules

open Rules

theorem cheapest_empty : cheapest [] = none := by simp [cheapest]

theorem newest_empty : newest [] = none := by simp [newest]

theorem head_or_empty (d : Int) : head_or [] d = d := by simp [head_or]

theorem unwrap_or_none (d : Int) : unwrap_or none d = d := by simp [unwrap_or]

theorem unwrap_or_some (v d : Int) : unwrap_or (some v) d = v := by simp [unwrap_or]

theorem positive_or_nil_nonpositive (x : Int) (h : x ≤ 0) : positive_or_nil x = none := by
  simp [positive_or_nil] <;> omega
