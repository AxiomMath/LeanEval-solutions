module

public import CFSG.Open.StatedDefs

/-!
# From "commutator mod scalars" to the projective statement
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open

/-- from "every `g` is a commutator mod scalars" to the projective statement -/
theorem commutatorSet_proj_of_mod_scalar (n q : ℕ) (K : Type) [Field K]
    (h : ∀ g ∈ StatedSU n q K, ∃ a ∈ StatedSU n q K, ∃ b ∈ StatedSU n q K,
      ∃ c ∈ StatedScalars (Fin n) K, a * b * a⁻¹ * b⁻¹ = g * c) :
    commutatorSet (StatedProj (StatedSU n q K)) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, ha, b, hb, c, hc, hab⟩ := h g.1 g.2
  refine ⟨(⟨a, ha⟩ : StatedSU n q K), (⟨b, hb⟩ : StatedSU n q K), ?_⟩
  rw [commutatorElement_def]
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
  have e : b * (a * (b⁻¹ * a⁻¹)) = (a * b * a⁻¹ * b⁻¹)⁻¹ := by group
  rw [e, hab, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact inv_mem hc

end CFSG.LeanEval.Ore
