module Cart
  Line = Data.define(:sku, :price, :quantity, :taxable)

  def self.subtotal(lines)
    lines.sum { |line| line.price * line.quantity }
  end

  def self.taxable_total(lines)
    lines.select { |line| line.taxable }.sum { |line| line.price * line.quantity }
  end

  def self.skus(lines)
    lines.map { |line| line.sku }
  end

  def self.quantities(lines)
    lines.collect { |line| line.quantity }
  end

  def self.discounted(lines, percent)
    lines.map { |line| line.with(price: line.price - line.price * percent / 100) }
  end

  def self.bulk_count(lines)
    lines.count { |line| line.quantity >= 10 }
  end

  def self.all_in_stock?(lines)
    lines.all? { |line| line.quantity > 0 }
  end

  def self.any_free?(lines)
    lines.any? { |line| line.price == 0 }
  end

  def self.none_negative?(lines)
    lines.none? { |line| line.price < 0 }
  end

  def self.without_empty(lines)
    lines.reject { |line| line.quantity == 0 }
  end

  def self.line_count(lines)
    lines.size
  end

  def self.empty_cart?(lines)
    lines.empty?
  end

  def self.has_lines?(lines)
    lines.any?
  end

  def self.same_cart?(a, b)
    a == b
  end

  def self.changed?(a, b)
    a != b
  end

  def self.find_sku(lines, sku)
    lines.find { |line| line.sku == sku }
  end

  def self.price_of(lines, sku)
    line = lines.find { |l| l.sku == sku }
    line.nil? ? 0 : line.price
  end

  def self.cheapest(lines)
    lines.min_by { |line| line.price }
  end

  def self.priciest(lines)
    lines.max_by { |line| line.price }
  end

  def self.first_sku(lines)
    first = lines.first
    first.nil? ? "" : first.sku
  end

  def self.last_line(lines)
    lines.last
  end

  def self.alphabetical_first(lines)
    lines.min_by { |line| line.sku }
  end

  def self.restock(lines, sku)
    line = lines.detect { |l| l.sku == sku }
    return nil if line.nil?
    line.with(quantity: line.quantity + 10)
  end

  def self.missing?(lines, sku)
    lines.find { |line| line.sku == sku }.nil?
  end

  def self.same_line?(a, b)
    a == b
  end

  def self.no_line?(line)
    line == nil
  end
end
