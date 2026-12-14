import Rules

namespace Rules

set_option linter.unusedSimpArgs false

theorem spec_discounted_1 (v_price : Int) (v_coupon : Int) (_h0 : (decide (v_price >= (0 : Int))) = true) (_h1 : (decide (v_coupon >= (0 : Int))) = true) :
    (let v_result := Rules.«discounted» v_price v_coupon; (decide (v_result >= (0 : Int))) = true) := by
  simp [Rules.«discounted», Rules.«shipping», Rules.«checkout»] at * <;> grind

theorem spec_discounted_2 (v_price : Int) (v_coupon : Int) (_h0 : (decide (v_price >= (0 : Int))) = true) (_h1 : (decide (v_coupon >= (0 : Int))) = true) :
    (let v_result := Rules.«discounted» v_price v_coupon; (decide (v_result <= v_price)) = true) := by
  simp [Rules.«discounted», Rules.«shipping», Rules.«checkout»] at * <;> grind

theorem spec_discounted_3 (v_price : Int) (v_coupon : Int) (_h0 : (decide (v_price >= (0 : Int))) = true) (_h1 : (decide (v_coupon >= (0 : Int))) = true) :
    (let v_result := Rules.«discounted» v_price v_coupon; ((decide (v_coupon >= v_price)) || ((v_result + v_coupon) == v_price)) = true) := by
  simp [Rules.«discounted», Rules.«shipping», Rules.«checkout»] at * <;> grind

theorem spec_shipping_1 (v_total : Int) (v_member : Bool)  :
    (let v_result := Rules.«shipping» v_total v_member; (decide (v_result >= (0 : Int))) = true) := by
  simp [Rules.«discounted», Rules.«shipping», Rules.«checkout»] at * <;> grind

theorem spec_shipping_2 (v_total : Int) (v_member : Bool)  :
    (let v_result := Rules.«shipping» v_total v_member; ((!v_member) || (v_result == (0 : Int))) = true) := by
  simp [Rules.«discounted», Rules.«shipping», Rules.«checkout»] at * <;> grind

theorem spec_checkout_1 (v_price : Int) (v_coupon : Int) (v_member : Bool)  :
    (let v_result := Rules.«checkout» v_price v_coupon v_member; (decide (v_result >= (0 : Int))) = true) := by
  simp [Rules.«discounted», Rules.«shipping», Rules.«checkout»] at * <;> grind

end Rules
