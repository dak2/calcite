import Rules

open Rules

theorem subtotal_empty : subtotal [] = 0 := by decide

theorem subtotal_one (s : String) (p q : Int) (t : Bool) : subtotal [Line.mk s p q t] = p * q := by
  simp [subtotal]

theorem without_empty_nil : without_empty [] = [] := by decide

theorem line_count_nil : line_count [] = 0 := by decide

theorem empty_cart_nil : «empty_cart?» [] = true := by decide

theorem same_cart_refl (a : List Line) : «same_cart?» a a = true := by simp [«same_cart?»]

theorem find_sku_empty (s : String) : find_sku [] s = none := by simp [find_sku]

theorem cheapest_empty : cheapest [] = none := by decide

theorem priciest_empty : priciest [] = none := by decide

theorem last_line_empty : last_line [] = none := by decide

theorem price_of_empty (s : String) : price_of [] s = 0 := by simp [price_of]

theorem missing_empty (s : String) : «missing?» [] s = true := by simp [«missing?»]

theorem no_line_none : «no_line?» none = true := by decide

theorem cheapest_single (l : Line) : cheapest [l] = some l := by simp [cheapest]
