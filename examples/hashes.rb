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

def base_rates
  { 1 => 100, 2 => 80 }
end

def rates_for(premium)
  premium ? { 1 => 90, 2 => 70 } : base_rates
end

def same_rates(rates)
  rates
end

def rate_of(tier)
  rates_for(false).fetch(tier, 0)
end

def fixed_rate(tier)
  rate_for({ 1 => 100, 3 => 60 }, tier)
end
