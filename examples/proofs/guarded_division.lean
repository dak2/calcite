import Rules

open Rules

theorem average_empty (t : Int) : average t 0 = 0 := by
  simp [average]
