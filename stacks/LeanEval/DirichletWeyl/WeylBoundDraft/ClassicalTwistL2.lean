module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CrossLevelRationalL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.ClassicalTwistCuspMeans

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ClassicalTwistL2
open Complex UpperHalfPlane MeasureTheory CompactQuotientL2 CuspidalZeroMode
open EffectiveNebentypus HyperbolicQuotient
variable {q : ℕ} [NeZero q]

lemma branch {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (a : ZMod q) :
    MemLp (fun z : ℍ => representative χ f (((a.val:ℝ)/(q:ℝ))+ᵥz)) 2
      (volume.restrict (gamma0Domain N)) := by
  have h := CrossLevelRationalL2.memLp (N:=N) χ (RationalTranslation.matrix ((a.val:ℚ)/q)) f
  change MemLp (fun z => representative χ f
    (FrickeRationalAffine.real (RationalTranslation.matrix ((a.val:ℚ)/q))•z)) 2 _ at h
  simpa only [RationalTranslation.point,Rat.cast_div,Rat.cast_natCast] using h

lemma transformed (χ : DirichletCharacter ℂ q) (f : DomainL2 q) :
    MemLp (ClassicalTwistCuspMeans.transformed χ f) 2 (volume.restrict (gamma0Domain (q*q))) := by
  unfold ClassicalTwistCuspMeans.transformed GaussTwist.apply GaussTwist.sum
  apply MemLp.const_mul
  apply memLp_finsetSum
  intro a _
  exact (branch χ f a).const_mul _

lemma actual (χ : DirichletCharacter ℂ q)
    (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    MemLp (OriginalGaussTwist.function χ u lam he) 2 (volume.restrict (gamma0Domain (q*q))) :=
  (transformed χ u.val).ae_eq ((ClassicalTwistCuspMeans.ae_actual χ u lam he hc).filter_mono
    (ae_mono Measure.restrict_le_self))

end DirichletWeylBound.ClassicalTwistL2
