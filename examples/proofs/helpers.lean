import Rules

open Rules

theorem delivery_options (x : Int) (b : Bool) : delivery x b = 0 ∨ delivery x b = 500 := by
  simp [delivery] at * <;> grind

theorem delivery_free (x : Int) (b : Bool) (_h : free? x b) : delivery x b = 0 := by
  simp [delivery] at * <;> grind
