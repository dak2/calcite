class Calcite
  # Keep the baseline in a separate namespace, including its helper calls.
  class Baseline < Calcite
    def namespace = "Before"
  end

  def compare(baseline)
    before = Baseline.new(baseline)
    # Not yet: Before.User and Rules.User are different Lean types.
    raise Error, "comparing records is unsupported" unless @records.empty? && before.records.empty?
    raise Error, "module names differ" unless @module_name == before.module_name
    added = @functions.keys - before.functions.keys
    removed = before.functions.keys - @functions.keys
    raise Error, "added methods: #{added.join(", ")}" unless added.empty?
    raise Error, "removed methods: #{removed.join(", ")}" unless removed.empty?

    names = @functions.keys.flat_map { |key| ["Before.«#{key}»", "Rules.«#{key}»"] }
    theorems = @functions.map do |key, f|
      old = before.functions.fetch(key)
      unless f.env.values == old.env.values && f.type == old.type
        raise Error, "signature changed for #{key}"
      end
      call = (["«#{key}»"] + f.env.keys.map { |arg| local(arg) }).join(" ")
      <<~LEAN
        theorem «equivalent_#{key}» #{binders(f)} :
            Before.#{call} = Rules.#{call} := by
          first
          | rfl
          | simp <;> grind
      LEAN
    end
    ["import Rules\n", before.definitions, "attribute [local simp] #{names.join(" ")}\n", *theorems].join("\n")
  end

  protected

  attr_reader :functions, :module_name, :records
end
