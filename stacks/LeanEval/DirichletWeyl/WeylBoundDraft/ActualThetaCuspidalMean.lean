module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaZeroMean

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaCuspidalMean
open UpperHalfPlane Complex MeasureTheory
open EffectiveNebentypus TernaryThetaPrincipalDomain
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
  (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ)

include hc in
/-- The actual smooth representative of the zero original class vanishes pointwise. -/
lemma representative_zero (hu : u.val = 0) :
    FrickeSmoothRepresentative.function χ u lam he = 0 := by
  apply FrickeSmoothRepresentative.unique χ u lam he hc continuous_const
  rw [hu]
  exact CuspidalZeroMode.representative_zero χ

include hc in
/-- The literal finite Gauss twist of the zero class is zero, including its normalization. -/
lemma twist_zero (hu : u.val = 0) : OriginalGaussTwist.function χ u lam he = 0 := by
  unfold OriginalGaussTwist.function
  rw [representative_zero χ u lam he hc hu]
  funext z
  simp [GaussTwist.apply, GaussTwist.sum]

include hc in
/-- Every genuine cuspidal original twist has mean zero on the original source domain.
The zero eigenvector case is handled separately, so no eigenvalue or coefficient assumption remains. -/
lemma mean_zero :
    (∫ z in domain (q*q), star (OriginalGaussTwist.function χ u lam he z)) = 0 := by
  by_cases hu : u.val = 0
  · rw [twist_zero χ u lam he hc hu]
    simp
  · exact ActualThetaZeroMean.mean_zero χ u lam he hc
      (OriginalCuspEigenvaluePositive.positive χ u lam he hc hu).ne'

include hc in
lemma zero_vector_period (v : ℝ) :
    TernaryThetaFiberPeriods.vectorPeriod (q*q) (OriginalGaussTwist.function χ u lam he) 0 v 0 = 0 := by
  rw [TernaryThetaZeroCoefficient.vectorPeriod_zero, mean_zero χ u lam he hc]

end DirichletWeylBound.ActualThetaCuspidalMean
