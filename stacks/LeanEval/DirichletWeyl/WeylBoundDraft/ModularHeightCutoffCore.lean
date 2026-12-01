module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ModularHeightCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ModularHeightCutoffCore
open HyperbolicQuotient ModularHeightCutoff CuspCompactCore Set
open scoped Pointwise MatrixGroups

def core (H : Subgroup EffectiveModular) (Y : ℝ) : Set UpperHalfPlane :=
  ⋃ i : EffectiveModular ⧸ H, (Quotient.out i)⁻¹ • truncated (2*Y)

lemma compact_core (H : Subgroup EffectiveModular) [H.FiniteIndex] (Y : ℝ) :
    IsCompact (core H Y) := by
  classical
  let := Fintype.ofFinite (EffectiveModular ⧸ H)
  apply isCompact_iUnion
  intro i
  have hc : Continuous (fun z : UpperHalfPlane => (Quotient.out i)⁻¹ • z) := by
    obtain ⟨a,ha⟩ := effectiveProjection_surjective ((Quotient.out i)⁻¹)
    rw [←ha]
    exact continuous_const_smul (a : GL (Fin 2) ℝ)
  exact (truncated_compact _).image hc

lemma invariant_effective (Y : ℝ) (g : EffectiveModular) (z : UpperHalfPlane) :
    cutoff Y (g • z) = cutoff Y z := by
  obtain ⟨a,rfl⟩ := effectiveProjection_surjective g
  exact invariant Y a z

/-- Compactness is on the actual finite union of truncated tiles, not asserted upstairs globally. -/
lemma support_domain_subset_core (H : Subgroup EffectiveModular) {Y : ℝ} (hY : 3 ≤ Y) :
    Function.support (cutoff Y) ∩ subgroupDomain H ⊆ core H Y := by
  rintro z ⟨hn,hz⟩
  obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hz
  apply mem_iUnion.mpr
  refine ⟨i,w,?_⟩
  refine ⟨⟨ModularGroup.fdo_subset_fd hw,?_⟩,rfl⟩
  have he := invariant_effective Y (Quotient.out i)⁻¹ w
  by_contra h
  exact hn (he.trans (cutoff_zero_fd hY w (ModularGroup.fdo_subset_fd hw) (le_of_not_ge h)))

/-- Every nonzero point can be moved into the compact core, including domain boundary points. -/
lemma support_orbit_core (H : Subgroup EffectiveModular) {Y : ℝ} (hY : 3 ≤ Y)
    (z : UpperHalfPlane) (hz : cutoff Y z ≠ 0) :
    ∃ h : H, h • z ∈ core H Y := by
  obtain ⟨a,ha⟩ := ModularGroup.exists_smul_mem_fd z
  let g := effectiveProjection a
  obtain ⟨h,hh⟩ := QuotientGroup.mk_out_eq_mul H g
  refine ⟨h⁻¹,mem_iUnion.mpr ⟨(g : EffectiveModular ⧸ H),?_⟩⟩
  rw [hh]
  refine ⟨g • z,⟨ha,?_⟩,?_⟩
  · by_contra hn
    have he := cutoff_zero_fd hY (g • z) ha (le_of_not_ge hn)
    exact hz ((invariant_effective Y g z).symm.trans he)
  · simp only [mul_inv_rev,mul_smul,inv_smul_smul]
    rfl

end DirichletWeylBound.ModularHeightCutoffCore
