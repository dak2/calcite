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
