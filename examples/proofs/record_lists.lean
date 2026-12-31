import Rules

open Rules

theorem subtotal_empty : subtotal [] = 0 := by decide

theorem subtotal_one (s : String) (p q : Int) (t : Bool) : subtotal [Line.mk s p q t] = p * q := by
  simp [subtotal]

theorem without_empty_nil : without_empty [] = [] := by decide

theorem line_count_nil : line_count [] = 0 := by decide

theorem empty_cart_nil : «empty_cart?» [] = true := by decide

theorem same_cart_refl (a : List Line) : «same_cart?» a a = true := by simp [«same_cart?»]
