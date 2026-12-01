module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineFiniteRationalTransfer
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedEvenSplitPeriod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualAffineFiniteTransfer
open UpperHalfPlane Complex MeasureTheory EffectiveNebentypus AutomorphicLaplacian
open TernaryThetaRamifiedSplitPeriod (rayPeriod)
variable {q : ℕ} [NeZero q]

lemma count_positive : 0<(AffineFiniteRationalTransfer.count q:ℝ) :=
  Nat.cast_pos.mpr (AffineFiniteRationalTransfer.count_pos q)

lemma count_ne_zero : (AffineFiniteRationalTransfer.count q:ℂ)≠0 :=
  Nat.cast_ne_zero.mpr (AffineFiniteRationalTransfer.count_pos q).ne'

variable (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- Genuine finite affine-test transfer of the unchanged original Gauss-twisted source. -/
def source : ℍ→ℂ := AffineFiniteRationalTransfer.transfer χ (OriginalGaussTwist.function χ u lam he)

lemma continuous : Continuous (source χ u lam he) :=
  AffineFiniteRationalTransfer.continuous χ _ (OriginalGaussTwist.continuous χ u lam he)

/-- The independently positive finite orbit count is the exact transfer scalar at every conductor. -/
lemma source_eq (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    source χ u lam he=fun z=>(AffineFiniteRationalTransfer.count q:ℂ)*OriginalGaussTwist.function χ u lam he z := by
  funext z
  exact AffineFiniteRationalTransfer.transfer_eq χ _ (ClassicalTwistCuspidal.level χ u lam he hc) z

lemma ray_period (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (s : ℝ) :
    rayPeriod (source χ u lam he) s=
      (AffineFiniteRationalTransfer.count q:ℂ)*rayPeriod (OriginalGaussTwist.function χ u lam he) s := by
  rw [source_eq χ u lam he hc]
  unfold rayPeriod
  simp_rw [mul_left_comm _ (AffineFiniteRationalTransfer.count q:ℂ)]
  exact integral_const_mul _ _

end DirichletWeylBound.ActualAffineFiniteTransfer
