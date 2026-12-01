module

public import CFSG.Open.StatedDefs
public import LeanEval.Ore.Lie.PSU.ThreeCore

/-!
# Ore for `PSU_3(q)`

Derives `ore_PSU_three` from the core statement in `PSU.ThreeCore`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open in
/-- Ore's conjecture for `PSU_3(q)`: every element of the (simple, non-abelian) projective special unitary group in dimension three over `𝔽_{q²}` is a commutator. -/
theorem ore_PSU_three (n q : ℕ) (K : Type) [Field K] [Finite K] (hK : Nat.card K = q ^ 2) (hn : n = 3)
    [Finite (StatedProj (StatedSU n q K))] [IsSimpleGroup (StatedProj (StatedSU n q K))] (hnc : ¬ IsMulCommutative (StatedProj (StatedSU n q K))) :
    commutatorSet (StatedProj (StatedSU n q K)) = Set.univ := by
  subst hn
  have h2 : q ≠ 2 := psu3_q_ne_two K q hK hnc
  have hq1 : 1 < q ^ 2 := hK ▸ Finite.one_lt_card
  have hq3 : 3 ≤ q := by
    have : 2 ≤ q := by
      by_contra h; push Not at h
      interval_cases q <;> simp at hq1
    omega
  ext x
  simp only [Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := su3_commutator_mod_scalar K q hK hq3 g.1 g.2
  refine ⟨(⟨a, ha⟩ : StatedSU 3 q K), (⟨b, hb⟩ : StatedSU 3 q K), ?_⟩
  rw [commutatorElement_def]
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
  have e : b * (a * (b⁻¹ * a⁻¹)) = (a * b * a⁻¹ * b⁻¹)⁻¹ := by group
  rw [e, h, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact inv_mem hc

end CFSG.LeanEval.Ore
