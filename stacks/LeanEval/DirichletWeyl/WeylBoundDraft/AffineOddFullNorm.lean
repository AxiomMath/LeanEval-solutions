module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AffineOddMassBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarThetaFullAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaAffineOddLift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineOddFullNorm
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing
open AffineCompactAdjoint TernaryThetaAffineOddFinite
open TernaryThetaAffineOddLift
variable {q : ℕ} [NeZero q]

lemma paired_domain_bound (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) (hF : Continuous F)
    (hd : AllCuspDecay F) {δ : ℝ} (hδ : 0<δ) :
    ∃B : ℝ,0≤B ∧ ∀z∈domain (q*q),∀τ : ℍ,δ≤τ.im →
      oddWeight τ*‖ScalarThetaCompactAdjoint.pairing (normalized χ) F z τ‖^2≤B := by
  obtain ⟨B,hB,h⟩ := ScalarThetaPairedMass.domain_bound (q*q)
    (AffineOddMassBounds.mass χ) F hF (AffineOddMassBounds.mass_nonneg χ) hd 18
    (fun K hK=>AffineOddMassBounds.compact_mass_bound χ hK hδ)
    (fun σ=>AffineOddMassBounds.cusp_mass_bound χ σ hδ)
  refine ⟨B,hB,?_⟩
  intro z hz τ hτ
  convert h z hz τ hτ using 1
  simp only [ScalarThetaPairedMass.pairedMass,AffineOddMassBounds.mass,
    ScalarThetaCompactAdjoint.pairing,norm_mul,norm_star,mul_pow]
  ring

lemma integrable_triple (χ ψ : DirichletCharacter ℂ q) (F G : ℍ → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hdF : AllCuspDecay F) (hdG : AllCuspDecay G) :
    Integrable (ScalarThetaCompactAdjoint.triple oddWeight (normalized χ) (normalized ψ) F G)
      ((volume.restrict ModularGroup.fdo).prod ((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q))))) :=
  ScalarThetaFullAdjoint.integrable_triple (q*q) oddWeight (normalized χ) (normalized ψ) F G
    continuous_oddWeight (fun τ=>(oddWeight_pos τ).le)
    (TernaryThetaAffineOddRegularity.continuous_normalized χ)
    (TernaryThetaAffineOddRegularity.continuous_normalized ψ) hF hG
    (paired_domain_bound χ F hF hdF (by norm_num)) (paired_domain_bound ψ G hG hdG (by norm_num))

/-- Full absolute selected scalar Gram identity, at the unchanged original q² covering degree. -/
lemma bilinear (χ ψ : DirichletCharacter ℂ q) (F G : ℍ → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hdF : AllCuspDecay F) (hdG : AllCuspDecay G) :
    (∫τ in ModularGroup.fdo,(oddWeight τ:ℂ)*lift χ F τ*star (lift ψ G τ)) =
      (coveringDegree (q*q):ℂ)⁻¹^2 * ∫p,star (F p.1)*G p.2*
        ScalarThetaCompactAdjoint.gramKernel oddWeight (normalized χ) (normalized ψ) ModularGroup.fdo p.1 p.2
        ∂((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q)))) :=
  ScalarThetaCompactAdjoint.bilinear (q*q) oddWeight (normalized χ) (normalized ψ) F G
    (integrable_triple χ ψ F G hF hG hdF hdG)

lemma integrable_source_kernel (χ ψ : DirichletCharacter ℂ q) (F G : ℍ → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hdF : AllCuspDecay F) (hdG : AllCuspDecay G) :
    Integrable (fun p : ℍ×ℍ=>star (F p.1)*G p.2*
      ScalarThetaCompactAdjoint.gramKernel oddWeight (normalized χ) (normalized ψ) ModularGroup.fdo p.1 p.2)
      ((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q)))) :=
  ScalarThetaCompactAdjoint.integrable_source_kernel (q*q) oddWeight (normalized χ) (normalized ψ) F G
    (integrable_triple χ ψ F G hF hG hdF hdG)

lemma integrable_mass (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F) :
    IntegrableOn (fun τ=>oddWeight τ*‖lift χ F τ‖^2) ModularGroup.fdo :=
  ScalarThetaFullAdjoint.integrable_lift_norm_sq (q*q) oddWeight (normalized χ) F
    (fun τ=>(oddWeight_pos τ).le) (integrable_triple χ χ F F hF hF hd hd)

def mass (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) : ℝ :=
  ∫τ in ModularGroup.fdo,oddWeight τ*‖lift χ F τ‖^2

lemma mass_nonneg (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) : 0≤mass χ F :=
  integral_nonneg (fun τ=>mul_nonneg (oddWeight_pos τ).le (sq_nonneg _))

lemma mass_eq (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) (hF : Continuous F) (hd : AllCuspDecay F) :
    (mass χ F:ℂ)=(coveringDegree (q*q):ℂ)⁻¹^2 * ∫p,star (F p.1)*F p.2*
      ScalarThetaCompactAdjoint.gramKernel oddWeight (normalized χ) (normalized χ) ModularGroup.fdo p.1 p.2
      ∂((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q)))) :=
  ScalarThetaFullAdjoint.norm_sq_eq (q*q) oddWeight (normalized χ) F (integrable_triple χ χ F F hF hF hd hd)

open EffectiveNebentypus AutomorphicLaplacian
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

lemma actual_integrable_mass (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    IntegrableOn (fun τ=>oddWeight τ*‖ActualThetaAffineOddLift.lift χ u lam he τ‖^2) ModularGroup.fdo :=
  integrable_mass χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)

lemma actual_mass_eq (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    (((∫τ in ModularGroup.fdo,oddWeight τ*‖ActualThetaAffineOddLift.lift χ u lam he τ‖^2):ℝ):ℂ)=
      (coveringDegree (q*q):ℂ)⁻¹^2 * ∫p,
        star (OriginalGaussTwist.function χ u lam he p.1)*OriginalGaussTwist.function χ u lam he p.2*
        ScalarThetaCompactAdjoint.gramKernel oddWeight (normalized χ) (normalized χ) ModularGroup.fdo p.1 p.2
        ∂((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q)))) :=
  mass_eq χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc)

end DirichletWeylBound.AffineOddFullNorm
