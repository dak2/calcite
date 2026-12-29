import Rules

open Rules

theorem rate_for_is_getD (h : Std.HashMap Int Int) (k : Int) : rate_for h k = h.getD k 0 := rfl

theorem rate_for_miss (h : Std.HashMap Int Int) (k : Int) (hk : h.contains k = false) : rate_for h k = 0 := by
  have hk' : k ∉ h := by simpa using hk
  simp [rate_for, Std.HashMap.getD_eq_fallback hk']

theorem rate_for_hit (h : Std.HashMap Int Int) (k v : Int) (hv : h[k]? = some v) : rate_for h k = v := by
  simp [rate_for, Std.HashMap.getD_eq_getD_getElem?, hv]

theorem priced_miss (h : Std.HashMap Int Int) (k b : Int) (hk : h.contains k = false) :
    priced h k b = b := by
  simp [priced, hk]

theorem empty_has_no_rates : no_rates? (∅ : Std.HashMap Int Int) = true := by
  simp [no_rates?]

theorem same_rates_id (h : Std.HashMap Int Int) : same_rates h = h := rfl

theorem rate_of_known : rate_of 2 = 80 := by
  simp [rate_of, rates_for, base_rates, Std.HashMap.ofList_eq_insertMany_empty, Std.HashMap.insertMany_cons,
    Std.HashMap.insertMany_nil]

theorem fixed_rate_unknown : fixed_rate 2 = 0 := by
  simp [fixed_rate, rate_for, Std.HashMap.ofList_eq_insertMany_empty, Std.HashMap.insertMany_cons, Std.HashMap.insertMany_nil, Std.HashMap.getD_insert]
