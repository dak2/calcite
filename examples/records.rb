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

  def self.birthday(user)
    User.new(name: user.name, age: user.age + 1, member: user.member)
  end

  def self.rename(user, name)
    user.with(name: name)
  end

  def self.same_person?(a, b)
    a == b
  end

  def self.different?(a, b)
    a != b
  end

  def self.guest(name)
    User.new(name, 0, false)
  end
end
