module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.Core
public import LeanEval.Ore.Lie.ExcSmall.RoutePFinal

/-! `F4(3)`: Ore for `AdjointQuotient F4 𝔽₃`. -/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem f4_three_adjointQuotient :
    commutatorSet (AdjointQuotient Tag.F4 (ZMod 3)) = Set.univ := by
  classical
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup Tag.F4 (ZMod 3))
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient Tag.F4 (ZMod 3)) = 1 :=
      (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1 (f4_three_ore_adj g hgc)
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end CFSG.LeanEval.Ore.ExcResidue.F4Three
