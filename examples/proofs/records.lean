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

theorem rename_keeps_age (u : User) (n : String) : (rename u n).age = u.age := rfl

theorem same_person_refl (u : User) : «same_person?» u u = true := by
  simp [«same_person?»]

theorem different_irrefl (u : User) : «different?» u u = false := by
  simp [«different?»]

theorem rename_sets_name (u : User) (n : String) : (rename u n).name = n := rfl

theorem older_is_different (u : User) : «different?» u (birthday u) = true := by
  have h : u ≠ { name := u.name, age := u.age + 1, member := u.member } := by
    intro h
    have : u.age = u.age + 1 := congrArg User.age h
    omega
  simp [«different?», birthday, h]
