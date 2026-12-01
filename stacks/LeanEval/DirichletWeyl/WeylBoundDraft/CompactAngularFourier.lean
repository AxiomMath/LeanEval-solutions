module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothL2Tests
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactReflectedLaplace

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactAngularFourier
open Complex MeasureTheory CompactSmoothL2Tests
open scoped FourierTransform ComplexConjugate

/-- The genuine angular Fourier amplitude of the original logarithmic compact seed. -/
def transform (g : space) (t : ℝ) : ℂ := CompactRealLaplace.transform g.val (I*(t:ℂ))

lemma transform_eq_fourier (g : space) (t : ℝ) : transform g t=𝓕 g.val (t/(2*Real.pi)) := by
  have he : 2*Real.pi*(t/(2*Real.pi))=t := by field_simp
  have ht : ReflectedFourierPair.tilt g.val 0=g.val := by
    funext x
    simp only [ReflectedFourierPair.tilt,neg_zero,zero_mul,Real.exp_zero,ofReal_one,one_mul]
  simpa only [transform,ofReal_zero,zero_add,he,ht] using CompactReflectedLaplace.transform_fourier g.val 0 (t/(2*Real.pi))

lemma critical_pair (g h : space) (t : ℝ) :
    CompactReflectedLaplace.pair g.val h.val ((1/2:ℂ)+I*(t:ℂ))=
      transform h t*conj (transform g (-t)) := by
  unfold CompactReflectedLaplace.pair
  rw [show ((1/2:ℂ)+I*(t:ℂ))-1/2=I*(t:ℂ) by ring,
    CompactReflectedLaplace.transform_conjugate]
  have he : conj (I*(t:ℂ))=I*((-t:ℝ):ℂ) := by
    simp only [map_mul,conj_I,conj_ofReal,ofReal_neg]
    ring
  rw [he]
  rfl

lemma integrable_pair (g h : space) : Integrable (fun t=>transform h t*conj (transform g t)) := by
  simp_rw [transform_eq_fourier]
  simpa only [div_eq_mul_inv] using
    (CompactFourierPairing.integrable_pair h.val g.val (smooth h) (smooth g)
      (support_bounds h) (support_bounds g)).comp_mul_right' (inv_ne_zero (by positivity : (2*Real.pi:ℝ)≠0))

lemma integrable_reflected_pair (g h : space) :
    Integrable (fun t=>transform h t*conj (transform g (-t))) := by
  simp_rw [transform_eq_fourier,neg_div]
  simpa only [div_eq_mul_inv] using
    (CompactFourierPairing.integrable_reflected_pair h.val g.val (smooth h) (smooth g)
      (support_bounds h) (support_bounds g)).comp_mul_right' (inv_ne_zero (by positivity : (2*Real.pi:ℝ)≠0))

/-- Angular Parseval retains precisely the original dt/(2pi) normalization. -/
lemma integral_pair (g h : space) :
    (2*Real.pi)⁻¹ • (∫ t,transform h t*conj (transform g t))=∫ r,h.val r*conj (g.val r) := by
  simp_rw [transform_eq_fourier]
  rw [Measure.integral_comp_div (fun t=>𝓕 h.val t*conj (𝓕 g.val t)) (2*Real.pi),
    abs_of_pos (by positivity : (0:ℝ)<2*Real.pi),smul_smul,
    inv_mul_cancel₀ (by positivity : (2*Real.pi:ℝ)≠0),one_smul]
  exact CompactFourierPairing.integral_pair h.val g.val (smooth h) (smooth g)
    (support_bounds h) (support_bounds g)

end DirichletWeylBound.CompactAngularFourier
