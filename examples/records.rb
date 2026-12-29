module Shop
  User = Data.define(:name, :age, :member)

  def self.adult?(user)
    user.age >= 18
  end

  def self.discount(user, price)
    user.member ? price - price / 10 : price
  end

  def self.label(user)
    user.name + (adult?(user) ? " (adult)" : " (minor)")
  end

  def self.same_user(user)
    user
  end
end
