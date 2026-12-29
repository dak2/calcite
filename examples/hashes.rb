def rate_for(rates, tier)
  rates.fetch(tier, 0)
end

def priced(rates, tier, base)
  rates.key?(tier) ? base * rates.fetch(tier, 0) / 100 : base
end

def table_size(rates)
  rates.size
end

def no_rates?(rates)
  rates.empty?
end

def local_rate(rates, tier)
  rate = rates.fetch(tier, 100)
  rate + rate_for(rates, tier)
end
