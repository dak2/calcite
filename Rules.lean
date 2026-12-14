namespace Rules

def «discounted» (v_price : Int) (v_coupon : Int) : Int :=
  (let v_balance := (v_price - v_coupon); (if (decide (v_balance < (0 : Int))) then (0 : Int) else v_balance))

def «shipping» (v_total : Int) (v_member : Bool) : Int :=
  (if (v_member || (decide (v_total >= (5000 : Int)))) then (0 : Int) else (500 : Int))

def «checkout» (v_price : Int) (v_coupon : Int) (v_member : Bool) : Int :=
  (let v_total := (Rules.«discounted» v_price v_coupon); (v_total + (Rules.«shipping» v_total v_member)))

end Rules
