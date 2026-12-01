module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticConstantPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticResidue
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspConstantSubtractedGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticCompactGram
open Classical Complex MeasureTheory AllCuspLogPackets CompactSmoothL2Tests
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)
include hχ

/-- The actual all-cusp residue equals exactly the Gram of the true constant projection. -/
lemma residue (g h : SingularCusp χ→space) :
    AllCuspBoundarySpectral.residue χ g h=AllCuspConstantSubtractedGram.constantGram χ g h := by
  unfold AllCuspBoundarySpectral.residue
  simp_rw [AllCuspResidueOne.residue_eq,AllCuspScatteringPole.kernelCompleted,
    AllCuspQuadraticResidue.completed_one χ hχ,AllCuspQuadraticConstantPairing.reflected_one]
  unfold AllCuspConstantSubtractedGram.constantGram
  rw [AllCuspQuadraticConstantPairing.inner_synthesis χ hχ,
    AllCuspQuadraticConstantPairing.inner_synthesis χ hχ,map_sum]
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  rfl

lemma correction_zero (g h : SingularCusp χ→space) :
    AllCuspConstantSubtractedGram.correction χ g h=0 := by
  rw [AllCuspConstantSubtractedGram.correction,residue χ hχ,sub_self]

/-- The missing quadratic compact identity, on the literal original synthesis minus constants. -/
lemma gram (g h : SingularCusp χ→space) :
    inner ℂ (AllCuspConstantSubtractedGram.synthesis χ g) (AllCuspConstantSubtractedGram.synthesis χ h)=
      (2*Real.pi)⁻¹ • AllCuspWeightedMatrix.form χ
        (fun i=>AllCuspWeightedCompactGram.weighted (g i))
        (fun i=>AllCuspWeightedCompactGram.weighted (h i)) := by
  rw [AllCuspConstantSubtractedGram.gram,correction_zero χ hχ,add_zero]

end DirichletWeylBound.AllCuspQuadraticCompactGram
