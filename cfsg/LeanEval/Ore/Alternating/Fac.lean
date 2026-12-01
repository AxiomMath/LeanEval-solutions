module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Cycle-type factorisations of permutations

Defines `Alt.Fac g s e`: `g` is a product of two permutations of the same cycle type supported in
`supp g`, with prescribed sign and optionally an even cycle. Factorisations of disjoint permutations
glue. Used in Ore's proof for `Aₙ` (Ore 1951; Miller 1899).
-/

public section

namespace CFSG.LeanEval.Ore.Alt

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `g = P * Q` with `P, Q` of the same cycle type, supported in `supp g`, `sign P = s`, and,
when `e` holds, `P` has an even-length cycle. -/
@[expose] def Fac (g : Perm α) (s : ℤˣ) (e : Prop) : Prop :=
  ∃ P Q : Perm α, g = P * Q ∧ P.cycleType = Q.cycleType ∧ P.support ⊆ g.support ∧
    Q.support ⊆ g.support ∧ sign P = s ∧ (e → ∃ n ∈ P.cycleType, Even n)

/-- Factorisations of disjoint permutations multiply: signs multiply and the even-cycle flags combine by `∨`. -/
theorem Fac.glue {g1 g2 : Perm α} {s1 s2 : ℤˣ} {e1 e2 : Prop} (h1 : Fac g1 s1 e1)
    (h2 : Fac g2 s2 e2) (hd : Disjoint g1 g2) : Fac (g1 * g2) (s1 * s2) (e1 ∨ e2) := by
  obtain ⟨P1, Q1, rfl, hc1, hp1, hq1, hs1, he1⟩ := h1
  obtain ⟨P2, Q2, rfl, hc2, hp2, hq2, hs2, he2⟩ := h2
  have dis : ∀ {A B : Perm α}, A.support ⊆ (P1 * Q1).support → B.support ⊆ (P2 * Q2).support →
      Disjoint A B := fun hA hB =>
    (disjoint_iff_disjoint_support.2 (Finset.disjoint_of_subset_left hA
      (Finset.disjoint_of_subset_right hB (disjoint_iff_disjoint_support.1 hd))))
  have d12 : Disjoint P1 P2 := dis hp1 hp2
  have d1q : Disjoint P1 Q2 := dis hp1 hq2
  have dq1 : Disjoint Q1 P2 := dis hq1 hp2
  have dqq : Disjoint Q1 Q2 := dis hq1 hq2
  refine ⟨P1 * P2, Q1 * Q2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc P1 * Q1 * (P2 * Q2) = P1 * (Q1 * P2) * Q2 := by group
      _ = P1 * (P2 * Q1) * Q2 := by rw [(Perm.Disjoint.commute dq1).eq]
      _ = _ := by group
  · rw [Perm.Disjoint.cycleType_mul d12, Perm.Disjoint.cycleType_mul dqq, hc1, hc2]
  · refine (support_mul_le _ _).trans ?_
    rw [Perm.Disjoint.support_mul hd]
    exact Finset.union_subset_union hp1 hp2
  · refine (support_mul_le _ _).trans ?_
    rw [Perm.Disjoint.support_mul hd]
    exact Finset.union_subset_union hq1 hq2
  · rw [map_mul, hs1, hs2]
  · rintro (h | h)
    · obtain ⟨n, hn, hev⟩ := he1 h
      exact ⟨n, by rw [Perm.Disjoint.cycleType_mul d12]; exact Multiset.mem_add.2 (Or.inl hn), hev⟩
    · obtain ⟨n, hn, hev⟩ := he2 h
      exact ⟨n, by rw [Perm.Disjoint.cycleType_mul d12]; exact Multiset.mem_add.2 (Or.inr hn), hev⟩

/-- Criterion: `P * Q` with `P` even with an odd commuting element, and `Q` of the same cycle type. -/
theorem mem_alt_comm {P Q : Perm α} (hct : P.cycleType = Q.cycleType) (hP : sign P = 1)
    (hz : ∃ z : Perm α, sign z = -1 ∧ Commute z P) (hg : P * Q ∈ alternatingGroup α) :
    (⟨P * Q, hg⟩ : alternatingGroup α) ∈ commutatorSet (alternatingGroup α) := by
  have hconj : IsConj P⁻¹ Q := by
    rw [isConj_iff_cycleType_eq, cycleType_inv, hct]
  obtain ⟨x, hx⟩ := isConj_iff.1 hconj
  -- hx : x * P⁻¹ * x⁻¹ = Q
  obtain ⟨z, hzs, hzc⟩ := hz
  have hPa : P ∈ alternatingGroup α := mem_alternatingGroup.2 hP
  have hx' : ∃ y : Perm α, y ∈ alternatingGroup α ∧ y * P⁻¹ * y⁻¹ = Q := by
    by_cases hxs : sign x = 1
    · exact ⟨x, mem_alternatingGroup.2 hxs, hx⟩
    · have hxs' : sign x = -1 := by
        rcases Int.units_eq_one_or (sign x) with h | h
        · exact absurd h hxs
        · exact h
      refine ⟨x * z, mem_alternatingGroup.2 (by rw [map_mul, hxs', hzs]; rfl), ?_⟩
      have : z * P⁻¹ * z⁻¹ = P⁻¹ := by
        have := (hzc.inv_right).eq
        rw [this]; group
      calc x * z * P⁻¹ * (x * z)⁻¹ = x * (z * P⁻¹ * z⁻¹) * x⁻¹ := by group
        _ = Q := by rw [this, hx]
  obtain ⟨y, hy, hyQ⟩ := hx'
  refine ⟨⟨P, hPa⟩, ⟨y, hy⟩, Subtype.ext ?_⟩
  simp only [commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [← hyQ]; group

end CFSG.LeanEval.Ore.Alt
