def fee_for(fees, country)
  fees.fetch(country, 0)
end

def shipping(fees, country, base)
  fees.key?(country) ? base + fees.fetch(country, 0) : base
end

def country_count(fees)
  fees.size
end

def no_fees?(fees)
  fees.empty?
end

def label_for(labels, code)
  labels.fetch(code, "unknown")
end

def known_label?(labels, code)
  labels.include?(code)
end

def tier_name(names, tier)
  names.fetch(tier, "basic")
end

def same_fees(fees)
  fees
end

def both_fees(fees, rates, country)
  fees.fetch(country, 0) + rates.fetch(country, 0)
end
