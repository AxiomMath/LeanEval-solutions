module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCompactWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedDyadicWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPrimal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortDyadicWeight

open Complex MeasureTheory Set CoupledPoissonWeight CoupledPoissonDomination
open scoped ContDiff FourierTransform

/-- The literal full-real normalization of each original short Bessel transform. -/
def coefficient (b : Bool) : ℂ := if b then 2/(Real.pi : ℂ) else 2*I

def kernel (b : Bool) : ℝ → ℝ → ℂ := if b then minusKernel else plusKernel

/-- The genuine dyadic weight includes the cubic reciprocal square root and original sign constants. -/
def weight {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) (x : Space) : ℂ :=
  coefficient b*AdmissibleShortCompactWeight.integrated (NormalizedDyadicWeight.cutoff n) χ T Δ d c (kernel b) x

lemma kernel_smooth (b : Bool) (t : ℝ) : ContDiffOn ℝ ∞ (kernel b t) (Ioi 0) := by
  cases b
  · exact contDiffOn_plusKernel t
  · exact contDiffOn_minusKernel t

lemma kernel_measurable (b : Bool) {x : ℝ} (hx : 0 < x) : Measurable (fun t => kernel b t x) := by
  cases b
  · exact measurable_plusKernel hx
  · exact measurable_minusKernel hx

lemma kernel_jets (b : Bool) {a : ℝ} (ha : 0 < a) : PolynomialCoupledJets.JetsOn (Ici a) (kernel b) := by
  cases b
  · exact PolynomialCoupledJets.plus ha
  · exact PolynomialCoupledJets.minus ha

lemma contDiff_weight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {Δ d c : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (hc : 0 < c) (n : DyadicSeries.Scale) (b : Bool) :
    ContDiff ℝ ∞ (weight χ T Δ d c n b) :=
  contDiff_const.mul (AdmissibleShortCompactWeight.contDiff_integrated (NormalizedDyadicWeight.cutoff n) χ T hΔ hd hc
    (kernel b) (kernel_smooth b) (fun _ hx => kernel_measurable b hx) (fun _ ha => kernel_jets b ha))

lemma hasCompactSupport_weight {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) : HasCompactSupport (weight χ T Δ d c n b) :=
  (AdmissibleShortCompactWeight.hasCompactSupport_integrated (NormalizedDyadicWeight.cutoff n) χ T Δ d c (kernel b)).mul_left

def schwartz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {Δ d c : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (hc : 0 < c) (n : DyadicSeries.Scale) (b : Bool) : SchwartzMap Space ℂ :=
  (hasCompactSupport_weight χ T Δ d c n b).toSchwartzMap (contDiff_weight χ T hΔ hd hc n b)

/-- Literal original plus/minus coupled transform, without replacing its shared GL₂ weights. -/
def original {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ x : ℝ) (b : Bool) : ℂ :=
  AdmissibleShortTransform.transform χ b T Δ y₁ y₂ x

/-- Exact original transform identity, valid also off the dyadic positive support. -/
lemma weight_eq_original {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) (x : Space) :
    weight χ T Δ d c n b x = ((DyadicPoisson.value n x/Real.sqrt (x 0*x 1*x 2) : ℝ) : ℂ)*
      original χ T Δ (x 0/q) (d^2*x 1*x 2/(q : ℝ)^2) (4*Real.pi*Real.sqrt (x 0*x 1*x 2)/c) b := by
  have harg (t : ℝ) : 2*I*(t : ℂ)=I*((2*t : ℝ) : ℂ) := by push_cast; ring
  cases b <;>
    simp only [weight,coefficient,kernel,original,Bool.false_eq_true,ite_false,ite_true,
      AdmissibleShortCompactWeight.integrated,AdmissibleShortTransform.transform]
  all_goals
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [AdmissibleShortCompactWeight.integrand,AdmissibleShortCompactWeight.spectralFactor,CompactCoupledWeight.spatial,
      NormalizedDyadicWeight.cutoff_value_eq,amplitude,afePair,firstVariable,secondVariable,besselArgument,
      plusKernel,minusKernel,AdmissibleShortCoupled.integrand,AdmissibleShortKernel.kernel,
      ShortBesselPolynomial.bessel,AdmissibleShortTransform.minusIntegrand,
      MinusBesselTransform.integrand,harg,Bool.false_eq_true,ite_false,ite_true]
    ring

/-- The new wrapper is literally the frozen actual newtest dyadic weight. -/
lemma weight_eq_actual {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) :
    weight χ T Δ d c n b=AdmissibleShortPrimal.dyadicWeight χ b T Δ d c n := by
  funext x
  simpa only [AdmissibleShortPrimal.dyadicWeight,original,firstVariable,secondVariable,besselArgument] using
    weight_eq_original χ T Δ d c n b x

theorem contDiff_actual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {Δ d c : ℝ} (hΔ : 0<Δ) (hd : 0<d) (hc : 0<c) (n : DyadicSeries.Scale) (b : Bool) :
    ContDiff ℝ ∞ (AdmissibleShortPrimal.dyadicWeight χ b T Δ d c n) := by
  rw [←weight_eq_actual]
  exact contDiff_weight χ T hΔ hd hc n b

lemma support_subset {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) : Function.support (weight χ T Δ d c n b) ⊆ DyadicPoisson.supportBox n := by
  intro x hx
  have hv : DyadicPoisson.value n x ≠ 0 := by
    intro hz
    apply hx
    rw [weight_eq_original,hz,zero_div,Complex.ofReal_zero,zero_mul]
  exact fun i => DyadicPoisson.value_support n hv i

/-- The spatial Fourier kernel is literally the Fourier integral of the original short transform. -/
lemma fourier_eq_original {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) (ξ : Space) :
    𝓕 (weight χ T Δ d c n b) ξ =
      ∫ x : Space, Complex.exp (-2*Real.pi*I*(inner ℝ x ξ : ℝ))*
        (((DyadicPoisson.value n x/Real.sqrt (x 0*x 1*x 2) : ℝ) : ℂ)*
          original χ T Δ (x 0/q) (d^2*x 1*x 2/(q : ℝ)^2) (4*Real.pi*Real.sqrt (x 0*x 1*x 2)/c) b) := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [weight_eq_original]
  simp only [smul_eq_mul]
  congr 2
  push_cast
  ring

end DirichletWeylBound.AdmissibleShortDyadicWeight
