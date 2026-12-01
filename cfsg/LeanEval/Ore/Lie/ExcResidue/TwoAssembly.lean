module

public import LeanEval.Ore.Lie.ExcResidue.TwoPending
public import LeanEval.Ore.Lie.ExcResidue.GaussTwo
public import LeanEval.Ore.Lie.ExcSmall.LeviCT5
public import LeanEval.Ore.Lie.ExcSmall.RoutePFinal

/-! Ore for `AdjointQuotient E7 𝔽₂` and `AdjointQuotient E8 𝔽₂` from the RG assembly. -/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  TwoData

theorem commConstBound_E7 : RootOps.commConstBound Tag.E7 = 1 := by decide
theorem commConstBound_E8 : RootOps.commConstBound Tag.E8 = 1 := by decide

theorem e7_two_adjointQuotient :
    commutatorSet (AdjointQuotient Tag.E7 (ZMod 2)) = Set.univ := by
  classical
  obtain ⟨ε, π, hπ⟩ := path_hom_ct (K := ZMod 2) (τ := Tag.E7) (node := nodeE7) isPath_E7
    pathRootsOK_E7 (Or.inr commConstBound_E7)
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup Tag.E7 (ZMod 2))
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient Tag.E7 (ZMod 2)) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · have hgauss := gauss_two (τ := Tag.E7) (K := ZMod 2) (by simp) g hgc
    obtain ⟨ω, hω⟩ := exists_inverting hπ isPath_E7 wE7 hw_E7 SE7 RE7 srf_E7
    have hcomm := rg_mem_commutatorSet isPath_E7 pathRootsOK_E7 hπ (twProd (ZMod 2) 6 SE7) ω hω
      (fpf_E7 hπ).1 (fpf_E7 hπ).2 cov_E7 g hgauss
    obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 hcomm
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

theorem e8_two_adjointQuotient :
    commutatorSet (AdjointQuotient Tag.E8 (ZMod 2)) = Set.univ := by
  classical
  obtain ⟨ε, π, hπ⟩ := path_hom_ct (K := ZMod 2) (τ := Tag.E8) (node := nodeE8) isPath_E8
    pathRootsOK_E8 (Or.inr commConstBound_E8)
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup Tag.E8 (ZMod 2))
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient Tag.E8 (ZMod 2)) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · have hgauss := gauss_two (τ := Tag.E8) (K := ZMod 2) (by simp) g hgc
    obtain ⟨ω, hω⟩ := exists_inverting hπ isPath_E8 wE8 hw_E8 SE8 RE8 srf_E8
    have hcomm := rg_mem_commutatorSet isPath_E8 pathRootsOK_E8 hπ (twProd (ZMod 2) 7 SE8) ω hω
      (fpf_E8 hπ).1 (fpf_E8 hπ).2 cov_E8 g hgauss
    obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 hcomm
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end CFSG.LeanEval.Ore.ExcResidue
