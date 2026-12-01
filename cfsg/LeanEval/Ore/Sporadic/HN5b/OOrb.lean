module

public import LeanEval.Ore.Sporadic.HN5b.OData
public import LeanEval.Ore.Sporadic.HN5b.OChk

/-! Abstract facts about the table-given set of vectors `Ω₂` (established by the kernel checks). -/

public section

namespace HN5b

structure OrbFacts (n : ℕ) (xs : ℕ → ℕ → ℕ) (α β : ℕ → ℕ) : Prop where
  xs_lt : ∀ j, j < 133 → ∀ r, r < n → xs j r < 5
  α_lt : ∀ i, i < n → α i < n
  β_lt : ∀ i, i < n → β i < n
  α_inj : ∀ i, i < n → ∀ j, j < n → α i = α j → i = j
  β_inj : ∀ i, i < n → ∀ j, j < n → β i = β j → i = j
  rowA : ∀ r, r < n → ∀ j, j < 133 →
    (∑ i ∈ Finset.range 133, Om.ent Om.mats 0 j i * xs i r) % 5 = xs j (α r)
  rowB : ∀ r, r < n → ∀ j, j < 133 →
    (∑ i ∈ Finset.range 133, Om.ent Om.mats 1 j i * xs i r) % 5 = xs j (β r)
  inj : ∀ r s, r < n → s < n → (∀ j, j < 133 → xs j r = xs j s) → r = s
  reach : ∀ P : ℕ → Prop, P 0 → (∀ i, i < n → P i → P (α i)) → (∀ i, i < n → P i → P (β i)) →
    ∀ i, i < n → P i

end HN5b
