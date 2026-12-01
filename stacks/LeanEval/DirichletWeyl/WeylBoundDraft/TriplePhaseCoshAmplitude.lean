module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusFullStationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoupledPlusInteriorConsumer
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseCoshAmplitude
open CoupledPoissonWeight CoupledPoissonDomination

/-- Bounded spectral kernel representing the true stationary amplitude at v=0. -/
def tanhKernel (t _x : ℝ) : ℂ := (Real.tanh (Real.pi*t) : ℂ)

lemma continuous_tanhKernel (x : ℝ) : Continuous (fun t => tanhKernel t x) := by
  simp only [tanhKernel,Real.tanh_eq_sinh_div_cosh]
  apply Complex.continuous_ofReal.comp
  exact ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)) (fun t => (Real.cosh_pos _).ne'))

lemma expJets_tanh (a : ℝ) : ExpJetsOn (Ici a) tanhKernel := by
  intro n
  refine ⟨1,0,by norm_num,le_rfl,?_⟩
  intro k _ t x _
  change ‖iteratedFDeriv ℝ k (fun _ : ℝ => (Real.tanh (Real.pi*t) : ℂ)) x‖ ≤ 1*Real.exp (0*|t|)
  by_cases hk : k=0
  · subst k
    simpa only [norm_iteratedFDeriv_zero,
      zero_mul,Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs] using (Real.abs_tanh_lt_one (Real.pi*t)).le
  · rw [iteratedFDeriv_const_of_ne hk]
    simp

/-- Actual normalized spatial spectral amplitude, defined using the original compact kernel integral. -/
def base {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) : Space → ℂ :=
  CompactCoupledWeight.integrated (NormalizedDyadicWeight.cutoff n) χ T d c tanhKernel

lemma contDiff_base {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0<T) (hd : 0<d) (hc : 0<c) (n : DyadicSeries.Scale) : ContDiff ℝ ∞ (base χ T d c n) :=
  CompactCoupledWeight.contDiff_integrated _ χ hT hd hc tanhKernel
    (fun _ => contDiffOn_const) (fun x _ => (continuous_tanhKernel x).measurable) (fun a _ => expJets_tanh a)

lemma base_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale)
    {x : Space} (hx : (NormalizedDyadicWeight.cutoff n).value x=0) : base χ T d c n x=0 := by
  simp only [base,CompactCoupledWeight.integrated,CompactCoupledWeight.integrand,
    CompactCoupledWeight.spatial,hx,Complex.ofReal_zero,zero_mul,mul_zero,integral_zero]

lemma compact_base {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) :
    HasCompactSupport (base χ T d c n) := CompactCoupledWeight.hasCompactSupport_integrated _ χ T d c tanhKernel

lemma base_eq_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : T≠0)
    (d c : ℝ) (n : DyadicSeries.Scale) (x : Space) :
    base χ T d c n x=( (NormalizedDyadicWeight.cutoff n).value x : ℂ)*(T : ℂ)^2*
      PlusCoshAmplitude.amplitude χ T (firstVariable q x) (secondVariable q d x) 0 := by
  unfold base CompactCoupledWeight.integrated PlusCoshAmplitude.amplitude
  simp only [mul_zero,Real.cos_zero,Complex.ofReal_one,mul_one]
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  unfold CompactCoupledWeight.integrand CompactCoupledWeight.spatial amplitude afePair tanhKernel spectralFactor
  rw [SpectralTest.lowTest_real]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hT]

/-- Positive extension of the Bessel argument, equal to the genuine one wherever the cutoff is nonzero. -/
def argument (c : ℝ) (n : DyadicSeries.Scale) (x : Space) : ℝ :=
  besselArgument c (NormalizedDyadicWeight.point n x)

lemma argument_pos {c : ℝ} (hc : 0<c) (n : DyadicSeries.Scale) (x : Space) : 0<argument c n x :=
  besselArgument_pos hc (NormalizedDyadicWeight.point_pos n x)

lemma contDiff_argument (c : ℝ) (n : DyadicSeries.Scale) : ContDiff ℝ ∞ (argument c n) := by
  have hp (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space => NormalizedDyadicWeight.point n x i) :=
    (contDiff_coordinate i).comp (contDiff_positivePoint (DyadicPoisson.cutoff n).lower)
  have hprod (x : Space) : 0<NormalizedDyadicWeight.point n x 0*NormalizedDyadicWeight.point n x 1*
      NormalizedDyadicWeight.point n x 2 :=
    mul_pos (mul_pos (NormalizedDyadicWeight.point_pos n x 0) (NormalizedDyadicWeight.point_pos n x 1))
      (NormalizedDyadicWeight.point_pos n x 2)
  exact (contDiff_const.mul (((hp 0).mul (hp 1) |>.mul (hp 2)).sqrt (fun x => (hprod x).ne'))).div_const c

lemma argument_eq {c : ℝ} (n : DyadicSeries.Scale) {x : Space}
    (hx : (NormalizedDyadicWeight.cutoff n).value x≠0) : argument c n x=besselArgument c x := by
  have hv : DyadicPoisson.value n x≠0 := (mul_ne_zero_iff.mp hx).1
  have he := CompactCoupledWeight.positivePoint_eq (DyadicPoisson.cutoff n) hv
  change besselArgument c (CoupledPoissonDomination.positivePoint (DyadicPoisson.cutoff n).lower x)=_
  rw [he]

/-- Signed amplitudes retain the true 1/(2i) normalization of the original plus transform. -/
def signedAmplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale) (x : Space) : ℂ :=
  (1/(2*I*(Real.pi : ℂ)))*(Real.sqrt (2*Real.pi/argument c n x) : ℂ)*base χ T d c n x*
    exp (I*((s*Real.pi/4 : ℝ) : ℂ))

lemma contDiff_signedAmplitude {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0<T) (hd : 0<d) (hc : 0<c) (s : ℝ) (n : DyadicSeries.Scale) :
    ContDiff ℝ ∞ (signedAmplitude χ T d c s n) := by
  have hr : ContDiff ℝ ∞ (fun x : Space => Real.sqrt (2*Real.pi/argument c n x)) :=
    (contDiff_const.div (contDiff_argument c n) (fun x => (argument_pos hc n x).ne')).sqrt
      (fun x => (div_pos (by positivity) (argument_pos hc n x)).ne')
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hr)).mul (contDiff_base χ hT hd hc n)).mul contDiff_const

lemma compact_signedAmplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale) :
    HasCompactSupport (signedAmplitude χ T d c s n) := (compact_base χ T d c n).mul_left.mul_right

end DirichletWeylBound.TriplePhaseCoshAmplitude
