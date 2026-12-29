import Rules

open Rules

theorem adult_at_18 (u : User) (h : u.age = 18) : «adult?» u = true := by
  simp [«adult?», h]

theorem member_discount (u : User) (h : u.member = true) (p : Int) : discount u p = p - p / 10 := by
  simp [discount, h]

theorem same_user_id (u : User) : same_user u = u := rfl

theorem birthday_age (u : User) : (birthday u).age = u.age + 1 := rfl

theorem guest_is_minor (n : String) : «adult?» (guest n) = false := by
  simp [«adult?», guest]
