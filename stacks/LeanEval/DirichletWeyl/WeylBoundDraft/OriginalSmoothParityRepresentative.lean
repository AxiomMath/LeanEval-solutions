module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalClassicalEigenvector
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalInfinityCoefficientParity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalSmoothParityRepresentative
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode
open EffectiveNebentypus AutomorphicLaplacian CuspNebentypus HyperbolicQuotient CompactQuotientGreen
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- A genuine singular chart exists because literal infinity is singular and the original atlas is complete. -/
lemma exists_singular (χ : DirichletCharacter ℂ q) :
    ∃ i : RationalCuspAtlas.Orbits q, Singular χ (RationalCuspAtlas.matrix i) := by
  obtain ⟨i,g,hg⟩ := CuspCompactCore.integral_cusp_complete (q := q) (1 : KloostermanCosets.SL2)
  exact ⟨i,CuspIntegralTransition.singular χ _ _ g hg (OriginalInfinityZeroMode.singular_one χ)⟩

omit [NeZero q] in
/-- Actual quotient reflection parity upgrades to everywhere parity for a continuous genuine representative. -/
lemma parity_of_ae (χ : DirichletCharacter ℂ q) (v : DomainL2 q) (c : ℂ)
    (hr : OriginalReflection.operator χ v=c • v) (F : UpperHalfPlane → ℂ)
    (hF : Continuous F) (he : representative χ v =ᵐ[volume] F) :
    ∀ z, F (UpperHalfPlane.J • z)=c*F z := by
  have hj := (measurePreserving_smul UpperHalfPlane.J volume).quasiMeasurePreserving.ae he
  have ho := OriginalReflection.operator_representative χ v
  rw [hr] at ho
  have ha : (fun z => F (UpperHalfPlane.J • z)) =ᵐ[volume] (fun z => c*F z) := by
    filter_upwards [he,hj,ho,representative_smul χ c v] with z hz hjz hoz hsz
    exact hjz.symm.trans (hoz.symm.trans (hsz.trans (congrArg (c*·) hz)))
  exact congrFun (PlaneHyperbolicAE.eq_of_ae ha
    (hF.comp (continuous_const_smul UpperHalfPlane.J)) (continuous_const.mul hF))

/-- Every original cuspidal weak eigenvector with reflection parity has an actual global smooth
classical automorphic representative of the SAME original L² vector with everywhere parity. -/
theorem exists_representative (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (hc : u.val ∈ CuspidalZeroModeClosed.closedSubmodule χ) (c : ℂ)
    (hr : OriginalReflection.operator χ u.val=c • u.val) :
    ∃ F : UpperHalfPlane → ℂ,
      ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper ∧
      (∀ g : effectiveGamma0 q, ∀ z, F (g • z)=character χ g * F z) ∧
      (∀ z, Delta F z=(lam:ℂ)*F z) ∧
      (representative χ u.val =ᵐ[volume] F) ∧ AEZeroMode χ F ∧
      (∀ z, F (UpperHalfPlane.J • z)=c*F z) ∧
      ∃ hF : MemLp F 2 (volume.restrict (gamma0Domain q)), hF.toLp F=u.val := by
  obtain ⟨i,hi⟩ := exists_singular χ
  obtain ⟨F,hsm,ha,hD,heq,hcusp,hF,hLp⟩ := OriginalClassicalEigenvector.exists_representative χ u lam he i hi hc
  exact ⟨F,hsm,ha,hD,heq,hcusp,parity_of_ae χ u.val c hr F
    (continuous_of_coord hsm.continuousOn) heq,hF,hLp⟩

end DirichletWeylBound.OriginalSmoothParityRepresentative
