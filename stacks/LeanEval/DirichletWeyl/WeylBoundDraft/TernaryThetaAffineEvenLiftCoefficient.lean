module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenCoefficient
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineEvenLift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaAffineEvenLiftCoefficient
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaAffineEvenGaussian
open TernaryThetaAffineEvenFinite TernaryThetaCosetTranslation
open TernaryThetaFrequency TernaryThetaAffineEvenCoefficient TernaryThetaPrincipalDomain
open TernaryThetaAffineEvenLift

open TernaryThetaKernelCoefficient (horizontal continuous_horizontal coefficient)
open TernaryThetaFrequency (norm_e continuous_e)
open TernaryThetaDomainPairing (AllCuspDecay)

variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (F : ℍ → ℂ) (hF : Continuous F)
  (hd : AllCuspDecay F)

include hF hd in
lemma integrable_product (n : ℤ) (v : ℝ) (hv : 0 < v) :
    Integrable (fun p : ℝ × ℍ => e (-frequency (q*q) 0 n*p.1)*pairing χ F p.2 (horizontal v hv p.1))
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (domain (q*q)))) := by
  let K : Set ℍ := horizontal v hv '' Icc 0 1
  have hK : IsCompact K := isCompact_Icc.image (continuous_horizontal v hv)
  obtain ⟨B,hB,hbound⟩ := domain_bound χ F hF hd hK
  let : IsFiniteMeasure (volume.restrict (domain (q*q))) :=
    isFiniteMeasure_restrict.mpr (volume_lt_top (q*q)).ne
  let : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hp : Continuous (fun p : ℝ×ℍ=>(p.2,horizontal v hv p.1)) :=
    continuous_snd.prodMk ((continuous_horizontal v hv).comp continuous_fst)
  have hc := (continuous_pairing χ F hF).comp hp
  have he : Continuous (fun p : ℝ×ℍ=>e (-frequency (q*q) 0 n*p.1)) :=
    continuous_e.comp (continuous_const.mul continuous_fst)
  apply (integrable_const B).mono' (he.mul hc).aestronglyMeasurable
  have hmem : ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (domain (q*q)))),
      p∈Ioc (0:ℝ) 1 ×ˢ domain (q*q) := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod (measurableSet_domain (q*q)))).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    filter_upwards [ae_restrict_mem (measurableSet_domain (q*q))] with z hz
    exact ⟨hx,hz⟩
  filter_upwards [hmem] with p hp
  change ‖e (-frequency (q*q) 0 n*p.1)*pairing χ F p.2 (horizontal v hv p.1)‖≤B
  rw [norm_mul,norm_e,one_mul]
  exact hbound p.2 hp.2 _ ⟨p.1,⟨hp.1.1.le,hp.1.2⟩,rfl⟩

include hF hd in
/-- Literal Fourier coefficient of the principal-domain theta lift as a genuine
quadratic-fiber period, with exact sqrt(v) and reciprocal effective degree. -/
lemma coefficient_lift (n : ℤ) (v : ℝ) (hv : 0 < v) :
    coefficient (q*q) 0 n (TernaryThetaAffineEvenLift.lift χ F) v hv =
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*
        ∫ z in domain (q*q), star (F z)*fiberSum χ n z v := by
  unfold coefficient TernaryThetaAffineEvenLift.lift TernaryThetaAffineEvenLift.integral
  have he0 : (fun x => e (-frequency (q*q) 0 n*x)*((coveringDegree (q*q):ℂ)⁻¹*
      ∫ z in domain (q*q), pairing χ F z (horizontal v hv x))) =
      fun x => (coveringDegree (q*q):ℂ)⁻¹ * ∫ z in domain (q*q),
        e (-frequency (q*q) 0 n*x)*pairing χ F z (horizontal v hv x) := by
    funext x
    rw [integral_const_mul]
    ring
  rw [he0,integral_const_mul]
  rw [integral_integral_swap (integrable_product χ F hF hd n v hv)]
  have he (z : ℍ) :
      (∫ x in Ioc (0:ℝ) 1, e (-frequency (q*q) 0 n*x)*pairing χ F z (horizontal v hv x)) =
      (Real.sqrt v:ℂ)*(star (F z)*fiberSum χ n z v) := by
    unfold pairing
    simp_rw [mul_left_comm (e _) (star (F z))]
    rw [integral_const_mul]
    change star (F z)*coefficient (q*q) 0 n (normalized χ z) v hv = _
    rw [normalized_coefficient]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  ring

include hF hd in
lemma integrable_fiber_pairing (n : ℤ) (v : ℝ) (hv : 0 < v) :
    Integrable (fun z => star (F z)*fiberSum χ n z v) (volume.restrict (domain (q*q))) := by
  have hi := (integrable_product χ F hF hd n v hv).integral_prod_right
  have he (z : ℍ) :
      (∫ x in Ioc (0:ℝ) 1, e (-frequency (q*q) 0 n*x)*pairing χ F z (horizontal v hv x)) =
      (Real.sqrt v:ℂ)*(star (F z)*fiberSum χ n z v) := by
    unfold pairing
    simp_rw [mul_left_comm (e _) (star (F z))]
    rw [integral_const_mul]
    change star (F z)*coefficient (q*q) 0 n (normalized χ z) v hv = _
    rw [normalized_coefficient]
    ring
  simp_rw [he] at hi
  have hs : (Real.sqrt v:ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hv).ne'
  convert! hi.const_mul (Real.sqrt v:ℂ)⁻¹ using 1
  funext z
  rw [←mul_assoc,inv_mul_cancel₀ hs,one_mul]

open EffectiveNebentypus AutomorphicLaplacian

/-- Literal original Gauss-source Fourier coefficient: all source continuity, decay, and
product integrability requirements are discharged. The normalization remains cover⁻¹ sqrt(v). -/
lemma actual_coefficient (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (n : ℤ) (v : ℝ) (hv : 0<v) :
    coefficient (q*q) 0 n (TernaryThetaAffineEvenLift.actual χ u lam he) v hv=
      (coveringDegree (q*q):ℂ)⁻¹*(Real.sqrt v:ℂ)*
        ∫z in domain (q*q),star (OriginalGaussTwist.function χ u lam he z)*fiberSum χ n z v :=
  coefficient_lift χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) n v hv

lemma actual_fiber_integrable (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
    (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) (n : ℤ) (v : ℝ) (hv : 0<v) :
    Integrable (fun z=>star (OriginalGaussTwist.function χ u lam he z)*fiberSum χ n z v)
      (volume.restrict (domain (q*q))) :=
  integrable_fiber_pairing χ _ (OriginalGaussTwist.continuous χ u lam he)
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) n v hv

end DirichletWeylBound.TernaryThetaAffineEvenLiftCoefficient
