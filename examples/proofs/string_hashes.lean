import Rules

open Rules

theorem fee_for_is_getD (h : Std.HashMap String Int) (c : String) : fee_for h c = h.getD c 0 := rfl

theorem fee_for_miss (h : Std.HashMap String Int) (c : String) (hc : h.contains c = false) : fee_for h c = 0 := by
  have hc' : c ∉ h := by simpa using hc
  simp [fee_for, Std.HashMap.getD_eq_fallback hc']

theorem shipping_miss (h : Std.HashMap String Int) (c : String) (b : Int) (hc : h.contains c = false) :
    shipping h c b = b := by
  simp [shipping, hc]

theorem label_for_miss (h : Std.HashMap String String) (c : String) (hc : h.contains c = false) :
    label_for h c = "unknown" := by
  have hc' : c ∉ h := by simpa using hc
  simp [label_for, Std.HashMap.getD_eq_fallback hc']

theorem empty_has_no_fees : no_fees? (∅ : Std.HashMap String Int) = true := by
  simp [no_fees?]

theorem same_fees_id (h : Std.HashMap String Int) : same_fees h = h := rfl

theorem tier_name_miss (h : Std.HashMap Int String) (t : Int) (ht : h.contains t = false) :
    tier_name h t = "basic" := by
  have ht' : t ∉ h := by simpa using ht
  simp [tier_name, Std.HashMap.getD_eq_fallback ht']
