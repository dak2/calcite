class Calcite
  # Keep the baseline in a separate namespace, including its helper calls.
  class Baseline < Calcite
    def namespace = "Before"
  end

  def compare(source, rbs: nil)
    before = Baseline.new(source, rbs: rbs)
    raise Error, "module names differ" unless @module_name == before.module_name
    added = @functions.keys - before.functions.keys
    removed = before.functions.keys - @functions.keys
    raise Error, "added methods: #{added.join(', ')}" unless added.empty?
    raise Error, "removed methods: #{removed.join(', ')}" unless removed.empty?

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
    ["import Rules\n", before.definitions, "attribute [local simp] #{names.join(' ')}\n", *theorems].join("\n")
  end

  protected

  attr_reader :functions, :module_name
end
