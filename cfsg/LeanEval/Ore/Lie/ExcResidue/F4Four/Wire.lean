module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.CoverTransferPending

/-!
# `F4(4)` adjoint quotient from the `A₂×A₁` Levi assembly
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem f4_four_adjointQuotient {K : Type} [Field K] [Finite K] [CharP K 2]
    (hK : Nat.card K = 4) :
    commutatorSet (AdjointQuotient Tag.F4 K) = Set.univ := by
  classical
  let e : GF4 ≃+* K := Classical.choice (GF4.ringcard K hK)
  ext gbar
  simp only [Set.mem_univ, iff_true]
  induction gbar using QuotientGroup.induction_on with
  | H g =>
  by_cases hgc : g ∈ Subgroup.center (adjointGroup Tag.F4 K)
  · refine ⟨1, 1, ?_⟩
    have : (QuotientGroup.mk g : AdjointQuotient Tag.F4 K) = 1 := (QuotientGroup.eq_one_iff g).2 hgc
    rw [this]; simp
  · obtain ⟨a', b', hab⟩ := mem_commutatorSet_iff.1
      (f4_four_of_cover hK e (coverStmt_of_GF4 e) g hgc)
    refine ⟨QuotientGroup.mk a', QuotientGroup.mk b', ?_⟩
    rw [← hab]
    simp [commutatorElement_def]

end CFSG.LeanEval.Ore.ExcResidue.F4Four
