module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareKLSeed
public import LeanEval.DirichletWeyl.WeylBoundDraft.KLIntegrableForward

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalKLSpatialRealization
open Complex MeasureTheory Set PositiveWeightedL2Core KLHilbertMeasures
open scoped Topology ComplexConjugate

/-- The literal spatial representative in the conventional dx/x measure. -/
def realize (φ : ℝ→ℂ) (x : ℝ) : ℂ := φ (x/(2*Real.pi))/(Real.sqrt (x/(2*Real.pi)):ℂ)

lemma continuous {φ : ℝ→ℂ} (hφ : ContinuousOn φ (Ioi 0)) :
    Continuous (fun x : Positive => realize φ x) := by
  have hp : 0<2*Real.pi := by positivity
  exact (hφ.comp_continuous (continuous_subtype_val.div_const _) (fun x => div_pos x.property hp)).div
    (by fun_prop) (fun x => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos x.property hp)).ne')

lemma density (φ : ℝ→ℂ) {x : ℝ} (hx : 0<x) :
    spatialWeight x * ‖realize φ x‖^2 =
      (2*Real.pi)⁻¹ * (‖φ ((2*Real.pi)⁻¹*x)‖^2/((2*Real.pi)⁻¹*x)^2) := by
  have hp : 0<2*Real.pi := by positivity
  have hx' : 0<x/(2*Real.pi) := div_pos hx hp
  rw [realize,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hx'.le]
  unfold spatialWeight
  rw [show (2*Real.pi)⁻¹*x=x/(2*Real.pi) by ring]
  field_simp

lemma integral_norm_sq (φ : ℝ→ℂ) :
    (∫x : Positive,‖realize φ x‖^2 ∂spatial)=∫y : ℝ in Ioi 0,‖φ y‖^2/y^2 := by
  rw [integral_spatial (fun x : ℝ => ‖realize φ x‖^2)]
  simp only [smul_eq_mul]
  calc
    _ = ∫x : ℝ in Ioi 0,(2*Real.pi)⁻¹*(‖φ ((2*Real.pi)⁻¹*x)‖^2/((2*Real.pi)⁻¹*x)^2) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x hx => density φ hx)
    _ = _ := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi (fun y : ℝ => ‖φ y‖^2/y^2) 0 (by positivity : 0<(2*Real.pi)⁻¹),mul_zero]
      simp only [inv_inv,smul_eq_mul]
      rw [←mul_assoc,inv_mul_cancel₀ (by positivity : 2*Real.pi≠0),one_mul]

lemma memLp {φ : ℝ→ℂ} (hφ : ContinuousOn φ (Ioi 0))
    (he : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0)) :
    MemLp (fun x : Positive => realize φ x) 2 spatial := by
  apply (memLp_two_iff_integrable_sq_norm (continuous hφ).measurable.aestronglyMeasurable).mpr
  rw [integrable_spatial (fun x : ℝ => ‖realize φ x‖^2)]
  have hi := (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ => ‖φ y‖^2/y^2) 0
    (by positivity : 0<(2*Real.pi)⁻¹)).mpr (by simpa only [mul_zero] using he)
  apply (hi.const_mul (2*Real.pi)⁻¹).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (density φ hx).symm

def vector (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0))
    (he : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0)) : Hspace :=
  (memLp hφ he).toLp (fun x : Positive => realize φ x)

lemma vector_ae (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0))
    (he : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0)) :
    (vector φ hφ he : Positive→ℂ)=ᵐ[spatial] fun x => realize φ x := (memLp hφ he).coeFn_toLp

lemma seed_eq (φ : ℝ→ℂ) {y : ℝ} (hy : 0<y) :
    PoincareKLSeed.seed (2*Real.pi) (realize φ) y=φ y := by
  rw [PoincareKLSeed.seed,realize,mul_div_cancel_left₀ y (by positivity : 2*Real.pi≠0),
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne')]

lemma transform_eq (φ : ℝ→ℂ) (t : ℝ) :
    OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ=
      KLIntegrableForward.raw (fun x : Positive => realize φ x) t := by
  rw [KLIntegrableForward.raw_eq_integral]
  have h := PoincareKLSeed.transform_eq (realize φ) t
  unfold OriginalPoincareBessel.transform PoincareKLSeed.forward at h
  unfold OriginalPoincareBessel.transform
  calc
    _ = ∫y : ℝ in Ioi 0,PoincareKLSeed.seed (2*Real.pi) (realize φ) y/(y:ℂ)^2 *
        conj (OriginalPoincareBessel.profile (I*(t:ℂ)) 1 y) := by
      exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => by rw [seed_eq φ hy])
    _ = _ := h.trans (setIntegral_congr_fun measurableSet_Ioi (fun x hx => by ring))

lemma forward_ae (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0))
    (he : IntegrableOn (fun y : ℝ => ‖φ y‖^2/y^2) (Ioi 0))
    (hi : Integrable (fun x : Positive => ‖realize φ x‖*‖BesselK.K 0 x‖) spatial) :
    (KLHilbertIsometry.forward (vector φ hφ he) : Positive→ℂ)=ᵐ[spectral]
      fun t => OriginalPoincareBessel.transform (I*(t:ℂ)) 1 φ := by
  simpa only [transform_eq] using KLIntegrableForward.forward_ae (continuous hφ) hi _ (vector_ae φ hφ he)

end DirichletWeylBound.OriginalKLSpatialRealization
