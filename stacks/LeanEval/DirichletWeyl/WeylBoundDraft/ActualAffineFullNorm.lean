module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineEvenFullNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineOddFullNorm
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarThetaTargetMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.TargetCompactExhaustion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualAffineFullNorm
open UpperHalfPlane Complex MeasureTheory Set Filter EffectiveNebentypus AutomorphicLaplacian
open TernaryThetaPrincipalDomain AffineCompactAdjoint
open scoped Topology
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

def evenMass : ℝ := ∫τ in ModularGroup.fdo,evenWeight τ*‖TernaryThetaAffineEvenLift.actual χ u lam he τ‖^2
def oddMass : ℝ := ∫τ in ModularGroup.fdo,oddWeight τ*‖ActualThetaAffineOddLift.lift χ u lam he τ‖^2

lemma evenMass_nonneg : 0≤evenMass χ u lam he :=
  integral_nonneg (fun τ=>mul_nonneg (evenWeight_pos τ).le (sq_nonneg _))
lemma oddMass_nonneg : 0≤oddMass χ u lam he :=
  integral_nonneg (fun τ=>mul_nonneg (oddWeight_pos τ).le (sq_nonneg _))

lemma even_integrable_mass (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    IntegrableOn (fun τ=>evenWeight τ*‖TernaryThetaAffineEvenLift.actual χ u lam he τ‖^2) ModularGroup.fdo := by
  exact AffineEvenFullNorm.integrable_mass χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)

lemma odd_integrable_mass (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    IntegrableOn (fun τ=>oddWeight τ*‖ActualThetaAffineOddLift.lift χ u lam he τ‖^2) ModularGroup.fdo :=
  AffineOddFullNorm.actual_integrable_mass χ u lam he hc

lemma even_integrable_mass_fd (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    IntegrableOn (fun τ=>evenWeight τ*‖TernaryThetaAffineEvenLift.actual χ u lam he τ‖^2) ModularGroup.fd := by
  unfold IntegrableOn
  rw [ScalarThetaTargetMass.restrict_fd_eq_fdo]
  exact even_integrable_mass χ u lam he hc

lemma odd_integrable_mass_fd (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    IntegrableOn (fun τ=>oddWeight τ*‖ActualThetaAffineOddLift.lift χ u lam he τ‖^2) ModularGroup.fd := by
  unfold IntegrableOn
  rw [ScalarThetaTargetMass.restrict_fd_eq_fdo]
  exact odd_integrable_mass χ u lam he hc

/-- Absolute full Gram for the unmodified actual affine even lift; its finite support excludes zero. -/
lemma evenMass_gram (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    (evenMass χ u lam he:ℂ)=(coveringDegree (q*q):ℂ)⁻¹^2 * ∫p,
      star (OriginalGaussTwist.function χ u lam he p.1)*OriginalGaussTwist.function χ u lam he p.2*
      ScalarThetaCompactAdjoint.gramKernel evenWeight (TernaryThetaAffineEvenFinite.normalized χ)
        (TernaryThetaAffineEvenFinite.normalized χ) ModularGroup.fdo p.1 p.2
      ∂((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q)))) := by
  unfold evenMass
  exact AffineEvenFullNorm.mass_eq χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)

lemma oddMass_gram (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    (oddMass χ u lam he:ℂ)=(coveringDegree (q*q):ℂ)⁻¹^2 * ∫p,
      star (OriginalGaussTwist.function χ u lam he p.1)*OriginalGaussTwist.function χ u lam he p.2*
      ScalarThetaCompactAdjoint.gramKernel oddWeight (TernaryThetaAffineOddFinite.normalized χ)
        (TernaryThetaAffineOddFinite.normalized χ) ModularGroup.fdo p.1 p.2
      ∂((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q)))) :=
  AffineOddFullNorm.actual_mass_eq χ u lam he hc

lemma even_compact_mass_gram (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    {K : Set ℍ} (hK : IsCompact K) :
    (((∫τ in K,evenWeight τ*‖TernaryThetaAffineEvenLift.actual χ u lam he τ‖^2):ℝ):ℂ)=
      (coveringDegree (q*q):ℂ)⁻¹^2 * ∫p,
        star (OriginalGaussTwist.function χ u lam he p.1)*OriginalGaussTwist.function χ u lam he p.2*
        ScalarThetaCompactAdjoint.gramKernel evenWeight (TernaryThetaAffineEvenFinite.normalized χ)
          (TernaryThetaAffineEvenFinite.normalized χ) K p.1 p.2
        ∂((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q)))) := by
  rw [←integral_complex_ofReal]
  convert even_bilinear χ χ _ _ (OriginalGaussTwist.continuous χ u lam he)
    (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) hK using 1
  congr 1
  funext τ
  simp only [TernaryThetaAffineEvenLift.actual,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.star_def,mul_assoc,Complex.mul_conj']

/-- The unmodified affine even kernel also represents the full norm by a compact-target limit. -/
lemma evenMass_kernel_limit (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    Tendsto (fun k : ℕ=>(coveringDegree (q*q):ℂ)⁻¹^2 * ∫p,
      star (OriginalGaussTwist.function χ u lam he p.1)*OriginalGaussTwist.function χ u lam he p.2*
      ScalarThetaCompactAdjoint.gramKernel evenWeight (TernaryThetaAffineEvenFinite.normalized χ)
        (TernaryThetaAffineEvenFinite.normalized χ) (CuspCompactCore.truncated (k:ℝ)) p.1 p.2
      ∂((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q)))))
      atTop (𝓝 (evenMass χ u lam he:ℂ)) := by
  have h := TargetCompactExhaustion.integral_tendsto _ (even_integrable_mass_fd χ u lam he hc)
  have h' := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have ht : (∫τ in ModularGroup.fd,evenWeight τ*‖TernaryThetaAffineEvenLift.actual χ u lam he τ‖^2)=
      evenMass χ u lam he := by
    unfold evenMass
    rw [ScalarThetaTargetMass.restrict_fd_eq_fdo]
  rw [ht] at h'
  apply h'.congr'
  exact Filter.Eventually.of_forall (fun k=>even_compact_mass_gram χ u lam he hc (CuspCompactCore.truncated_compact _))

lemma evenMass_pos (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    {τ : ℍ} (hv : 1<τ.im) (hne : TernaryThetaAffineEvenLift.actual χ u lam he τ≠0) :
    0<evenMass χ u lam he :=
  ScalarThetaTargetMass.mass_pos_of_high_value evenWeight _ continuous_evenWeight evenWeight_pos
    (TernaryThetaAffineEvenLift.actual_continuous χ u lam he hc)
    (TernaryThetaAffineEvenLift.actual_translation χ u lam he)
    (even_integrable_mass χ u lam he hc) hv hne

lemma oddMass_pos (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)
    {τ : ℍ} (hv : 1<τ.im) (hne : ActualThetaAffineOddLift.lift χ u lam he τ≠0) :
    0<oddMass χ u lam he :=
  ScalarThetaTargetMass.mass_pos_of_high_value oddWeight _ continuous_oddWeight oddWeight_pos
    (ActualThetaAffineOddLift.continuous χ u lam he hc)
    (ActualThetaAffineOddLift.translation χ u lam he)
    (odd_integrable_mass χ u lam he hc) hv hne

end DirichletWeylBound.ActualAffineFullNorm
