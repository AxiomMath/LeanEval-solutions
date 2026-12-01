module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineIndex
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenFinite
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRectangularEvenKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineComponents
open UpperHalfPlane TernaryThetaLattice TernaryThetaAffineCoordinates TernaryThetaAffineIndex
open TernaryThetaSelectedDilation TernaryGaussianLattice
variable {q : ℕ} [NeZero q]

/-- Literal affine odd kernel as one actual rectangular component. -/
lemma odd_raw (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaAffineOddFinite.raw χ z τ=
      TernaryThetaRectangularVectorKernel.raw (width (q*q)) (period (q*q))
        (residueIndex (q*q)) (halfSource z) τ := by
  unfold TernaryThetaAffineOddFinite.raw TernaryThetaAffineOddFinite.term
  rw [tsum_selected,←(coordinateEquiv (q*q)).tsum_eq]
  apply tsum_congr
  intro w
  rw [coordinate_real,test_dilate]
  rfl

lemma odd_normalized (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaAffineOddFinite.normalized χ z τ=
      TernaryThetaRectangularVectorKernel.normalized (width (q*q)) (period (q*q))
        (residueIndex (q*q)) (halfSource z) τ := by
  rw [TernaryThetaAffineOddFinite.normalized,odd_raw]
  rfl

/-- Literal affine even kernel as the SAME rectangular component, with no scalar correction. -/
lemma even_raw (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaAffineEvenFinite.raw χ z τ=
      TernaryThetaRectangularEvenKernel.raw (width (q*q)) (period (q*q))
        (residueIndex (q*q)) (halfSource z) τ := by
  unfold TernaryThetaAffineEvenFinite.raw TernaryThetaAffineEvenFinite.term
  rw [tsum_selected,←(coordinateEquiv (q*q)).tsum_eq]
  apply tsum_congr
  intro w
  rw [coordinate_real,gaussian_dilate]
  rfl

lemma even_normalized (χ : DirichletCharacter ℂ q) (z τ : ℍ) :
    TernaryThetaAffineEvenFinite.normalized χ z τ=
      TernaryThetaRectangularEvenKernel.normalized (width (q*q)) (period (q*q))
        (residueIndex (q*q)) (halfSource z) τ := by
  rw [TernaryThetaAffineEvenFinite.normalized,even_raw]
  rfl

end DirichletWeylBound.TernaryThetaAffineComponents
