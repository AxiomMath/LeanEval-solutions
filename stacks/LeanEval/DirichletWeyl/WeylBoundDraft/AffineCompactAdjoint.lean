module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarThetaCompactAdjoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineOddLift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AffineCompactAdjoint
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaPrincipalDomain TernaryThetaDomainPairing
variable {q : ℕ} [NeZero q]

/-- Actual positive-half-weight Petersson density factor. -/
def evenWeight (τ : ℍ) : ℝ := Real.sqrt τ.im
/-- Actual negative-half-weight Petersson density factor. -/
def oddWeight (τ : ℍ) : ℝ := (Real.sqrt τ.im)⁻¹
lemma evenWeight_pos (τ : ℍ) : 0<evenWeight τ := Real.sqrt_pos.mpr τ.im_pos
lemma oddWeight_pos (τ : ℍ) : 0<oddWeight τ := inv_pos.mpr (evenWeight_pos τ)
lemma continuous_evenWeight : Continuous evenWeight := Real.continuous_sqrt.comp UpperHalfPlane.continuous_im
lemma continuous_oddWeight : Continuous oddWeight := continuous_evenWeight.inv₀ (fun τ=>(evenWeight_pos τ).ne')

lemma even_integrable_triple (χ ψ : DirichletCharacter ℂ q) (F G : ℍ → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hdF : AllCuspDecay F) (hdG : AllCuspDecay G)
    {K : Set ℍ} (hK : IsCompact K) :
    Integrable (ScalarThetaCompactAdjoint.triple evenWeight
      (TernaryThetaAffineEvenFinite.normalized χ) (TernaryThetaAffineEvenFinite.normalized ψ) F G)
      ((volume.restrict K).prod ((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q))))) :=
  ScalarThetaCompactAdjoint.integrable_triple (q*q) evenWeight
    (TernaryThetaAffineEvenFinite.normalized χ) (TernaryThetaAffineEvenFinite.normalized ψ) F G continuous_evenWeight
    (TernaryThetaAffineEvenFinite.continuous_normalized χ)
    (TernaryThetaAffineEvenFinite.continuous_normalized ψ) hF hG hK
    (TernaryThetaAffineEvenLift.domain_bound χ F hF hdF hK)
    (TernaryThetaAffineEvenLift.domain_bound ψ G hG hdG hK)

lemma odd_integrable_triple (χ ψ : DirichletCharacter ℂ q) (F G : ℍ → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hdF : AllCuspDecay F) (hdG : AllCuspDecay G)
    {K : Set ℍ} (hK : IsCompact K) :
    Integrable (ScalarThetaCompactAdjoint.triple oddWeight
      (TernaryThetaAffineOddFinite.normalized χ) (TernaryThetaAffineOddFinite.normalized ψ) F G)
      ((volume.restrict K).prod ((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q))))) :=
  ScalarThetaCompactAdjoint.integrable_triple (q*q) oddWeight
    (TernaryThetaAffineOddFinite.normalized χ) (TernaryThetaAffineOddFinite.normalized ψ) F G continuous_oddWeight
    (TernaryThetaAffineOddRegularity.continuous_normalized χ)
    (TernaryThetaAffineOddRegularity.continuous_normalized ψ) hF hG hK
    (TernaryThetaAffineOddDomainPairing.domain_bound χ F hF hdF hK)
    (TernaryThetaAffineOddDomainPairing.domain_bound ψ G hG hdG hK)

/-- Exact selected even adjoint with both full ORIGINAL source domains. -/
lemma even_bilinear (χ ψ : DirichletCharacter ℂ q) (F G : ℍ → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hdF : AllCuspDecay F) (hdG : AllCuspDecay G)
    {K : Set ℍ} (hK : IsCompact K) :
    (∫ τ in K, (evenWeight τ:ℂ)*TernaryThetaAffineEvenLift.lift χ F τ*
      star (TernaryThetaAffineEvenLift.lift ψ G τ)) =
      (coveringDegree (q*q):ℂ)⁻¹^2 * ∫ p, star (F p.1)*G p.2*
        ScalarThetaCompactAdjoint.gramKernel evenWeight
          (TernaryThetaAffineEvenFinite.normalized χ)
          (TernaryThetaAffineEvenFinite.normalized ψ) K p.1 p.2
        ∂((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q)))) :=
  ScalarThetaCompactAdjoint.bilinear (q*q) evenWeight
    (TernaryThetaAffineEvenFinite.normalized χ) (TernaryThetaAffineEvenFinite.normalized ψ) F G (even_integrable_triple χ ψ F G hF hG hdF hdG hK)

/-- Exact selected odd adjoint with the literal reciprocal sqrt(v) weight. -/
lemma odd_bilinear (χ ψ : DirichletCharacter ℂ q) (F G : ℍ → ℂ)
    (hF : Continuous F) (hG : Continuous G) (hdF : AllCuspDecay F) (hdG : AllCuspDecay G)
    {K : Set ℍ} (hK : IsCompact K) :
    (∫ τ in K, (oddWeight τ:ℂ)*TernaryThetaAffineOddLift.lift χ F τ*
      star (TernaryThetaAffineOddLift.lift ψ G τ)) =
      (coveringDegree (q*q):ℂ)⁻¹^2 * ∫ p, star (F p.1)*G p.2*
        ScalarThetaCompactAdjoint.gramKernel oddWeight
          (TernaryThetaAffineOddFinite.normalized χ)
          (TernaryThetaAffineOddFinite.normalized ψ) K p.1 p.2
        ∂((volume.restrict (domain (q*q))).prod (volume.restrict (domain (q*q)))) :=
  ScalarThetaCompactAdjoint.bilinear (q*q) oddWeight
    (TernaryThetaAffineOddFinite.normalized χ) (TernaryThetaAffineOddFinite.normalized ψ) F G (odd_integrable_triple χ ψ F G hF hG hdF hdG hK)

end DirichletWeylBound.AffineCompactAdjoint
