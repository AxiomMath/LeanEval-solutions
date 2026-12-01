module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseCoshAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseFourierBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff FourierTransform
namespace DirichletWeylBound.TriplePhaseCoshMain
open CoupledPoissonWeight TriplePhaseCoshAmplitude TriplePhaseFourier

/-- The two actual oscillatory spatial main terms. -/
def main {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) (x : Space) : ℂ :=
  oscillatoryMain 1 c (signedAmplitude χ T d c 1 n) x+
    oscillatoryMain (-1) c (signedAmplitude χ T d c (-1) n) x

def remainder {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) (x : Space) : ℂ :=
  NormalizedDyadicWeight.plus χ T d c n x-main χ T d c n x

lemma exp_pair (r θ : ℝ) : exp (I*(r : ℂ))*exp (I*(θ : ℂ))+
    exp (-I*(r : ℂ))*exp (-I*(θ : ℂ))=2*(Real.cos (r+θ) : ℂ) := by
  rw [← Complex.exp_add,← Complex.exp_add,Complex.ofReal_cos,Complex.cos]
  have hp : I*(r : ℂ)+I*(θ : ℂ)=((r+θ : ℝ) : ℂ)*I := by push_cast; ring
  have hn : -I*(r : ℂ)+ -I*(θ : ℂ)= -((r+θ : ℝ) : ℂ)*I := by push_cast; ring
  rw [hp,hn]
  ring

/-- Exact 2i normalization linking the signed main to the frozen stationary cosh result. -/
lemma main_eq {q : ℕ} (χ : DirichletCharacter ℂ q) {T : ℝ} (hT : T≠0)
    (d c : ℝ) (n : DyadicSeries.Scale) (x : Space) :
    (2*I)*main χ T d c n x=((NormalizedDyadicWeight.cutoff n).value x : ℂ)*
      CoshLocalizedPlus.stationaryMain χ 0 0 T (firstVariable q x) (secondVariable q d x) (besselArgument c x) := by
  by_cases hx : (NormalizedDyadicWeight.cutoff n).value x=0
  · simp only [main,oscillatoryMain,signedAmplitude,base_zero χ T d c n hx,hx,
      mul_zero,zero_mul,add_zero,Complex.ofReal_zero]
  have hp : (I*((2*Real.pi/c : ℝ) : ℂ))*((2*(1 : ℝ)*TriplePhaseGeometry.height x : ℝ) : ℂ)=
      I*(besselArgument c x : ℂ) := by unfold besselArgument TriplePhaseGeometry.height; push_cast; ring
  have hn : (I*((2*Real.pi/c : ℝ) : ℂ))*((2*(-1 : ℝ)*TriplePhaseGeometry.height x : ℝ) : ℂ)=
      -I*(besselArgument c x : ℂ) := by unfold besselArgument TriplePhaseGeometry.height; push_cast; ring
  have hθ : I*(((-1 : ℝ)*Real.pi/4 : ℝ) : ℂ)= -I*((Real.pi/4 : ℝ) : ℂ) := by push_cast; ring
  unfold main oscillatoryMain signedAmplitude
  rw [hp,hn,argument_eq n hx,base_eq_amplitude χ hT d c n x]
  simp only [one_mul,hθ]
  have he := exp_pair (besselArgument c x) (Real.pi/4)
  unfold CoshLocalizedPlus.stationaryMain
  rw [CoshLocalizedAmplitude.normalizedAmplitude_zero]
  linear_combination (norm := ring_nf) ((2*I)*(1/(2*I*(Real.pi : ℂ)))*(Real.sqrt (2*Real.pi/besselArgument c x) : ℂ)*
    ((NormalizedDyadicWeight.cutoff n).value x : ℂ)*(T : ℂ)^2*
    PlusCoshAmplitude.amplitude χ T (firstVariable q x) (secondVariable q d x) 0)*he
  simp only [mul_inv_cancel₀ I_ne_zero,one_mul,sub_self]

lemma continuous_oscillatoryMain (s c : ℝ) {a : Space → ℂ} (ha : Continuous a) :
    Continuous (oscillatoryMain s c a) := by
  have hh : Continuous TriplePhaseGeometry.height := by unfold TriplePhaseGeometry.height; fun_prop
  unfold oscillatoryMain
  fun_prop

lemma continuous_main {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0<T) (hd : 0<d) (hc : 0<c) (n : DyadicSeries.Scale) : Continuous (main χ T d c n) :=
  (continuous_oscillatoryMain _ _ (contDiff_signedAmplitude χ hT hd hc 1 n).continuous).add
    (continuous_oscillatoryMain _ _ (contDiff_signedAmplitude χ hT hd hc (-1) n).continuous)

lemma compact_main {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) :
    HasCompactSupport (main χ T d c n) :=
  (compact_signedAmplitude χ T d c 1 n).mul_left.add (compact_signedAmplitude χ T d c (-1) n).mul_left

lemma continuous_remainder {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0<T) (hd : 0<d) (hc : 0<c) (n : DyadicSeries.Scale) : Continuous (remainder χ T d c n) :=
  (NormalizedDyadicWeight.plusSchwartz χ hT hd hc n).continuous.sub (continuous_main χ hT hd hc n)

lemma compact_remainder {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale) :
    HasCompactSupport (remainder χ T d c n) :=
  (CompactCoupledWeight.hasCompactSupport_integrated _ χ T d c plusKernel).sub (compact_main χ T d c n)

/-- Exact Fourier decomposition with the actual residual, not an assumed asymptotic identity. -/
theorem fourier_decomposition {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T d c : ℝ}
    (hT : 0<T) (hd : 0<d) (hc : 0<c) (n : DyadicSeries.Scale) (m : Fin 3 → ℝ) :
    𝓕 (NormalizedDyadicWeight.plus χ T d c n) (frequency c m)=
      TriplePhaseIntegral.integral 1 1 c m (signedAmplitude χ T d c 1 n)+
      TriplePhaseIntegral.integral (-1) 1 c m (signedAmplitude χ T d c (-1) n)+
      𝓕 (remainder χ T d c n) (frequency c m) := by
  have he := TriplePhaseFourierBounds.fourier_sub (NormalizedDyadicWeight.plusSchwartz χ hT hd hc n).continuous
    (continuous_main χ hT hd hc n)
    (CompactCoupledWeight.hasCompactSupport_integrated _ χ T d c plusKernel) (compact_main χ T d c n) (frequency c m)
  have hm := TriplePhaseFourierBounds.fourier_add
    (continuous_oscillatoryMain 1 c (contDiff_signedAmplitude χ hT hd hc 1 n).continuous)
    (continuous_oscillatoryMain (-1) c (contDiff_signedAmplitude χ hT hd hc (-1) n).continuous)
    (compact_signedAmplitude χ T d c 1 n).mul_left (compact_signedAmplitude χ T d c (-1) n).mul_left (frequency c m)
  change 𝓕 (remainder χ T d c n) (frequency c m)=_ at he
  change 𝓕 (main χ T d c n) (frequency c m)=_ at hm
  rw [hm,fourier_eq_integral,fourier_eq_integral] at he
  change 𝓕 (remainder χ T d c n) (frequency c m)=
    𝓕 (NormalizedDyadicWeight.plus χ T d c n) (frequency c m)-_ at he
  linear_combination -he

def errorBound (N : ℕ) (C D T c : ℝ) (n : DyadicSeries.Scale) (x : Space) : ℝ :=
  |(NormalizedDyadicWeight.cutoff n).value x|/2*
    (C*T^6*(argument c n x)^(-3/2 : ℝ)+D*T^(N+2)*(argument c n x)^(-(N : ℝ)))

lemma integrable_errorBound (N : ℕ) (C D T : ℝ) {c : ℝ} (hc : 0<c) (n : DyadicSeries.Scale) :
    Integrable (errorBound N C D T c n) := by
  have hr (p : ℝ) : Continuous (fun x => (argument c n x)^p) :=
    (contDiff_argument c n).continuous.rpow_const (fun x => Or.inl (argument_pos hc n x).ne')
  have hh := (NormalizedDyadicWeight.cutoff n).smooth.continuous.abs
  have ht : Continuous (errorBound N C D T c n) := by unfold errorBound; fun_prop
  apply ht.integrable_of_hasCompactSupport
  exact (((NormalizedDyadicWeight.cutoff n).compact.comp_left (by simp : |(0 : ℝ)|=0)).mul_right).mul_right

/-- The frozen full-cosh theorem gives explicit, genuinely uniform spatial and Fourier remainders. -/
theorem exists_remainder_bound (N : ℕ) : ∃ C D : ℝ, 0<C ∧ 0<D ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ) (n : DyadicSeries.Scale),
      1≤T → 0<d → 0<c →
      (∀ x, ‖remainder χ T d c n x‖≤errorBound N C D T c n x) ∧
      (∀ ξ : Space, ‖𝓕 (remainder χ T d c n) ξ‖≤∫ x : Space, errorBound N C D T c n x) := by
  obtain ⟨C,D,hC,hD,hb⟩ := PlusFullStationary.exists_transform_remainder N
  refine ⟨C,D,hC,hD,?_⟩
  intro q _ χ T d c n hT hd hc
  have hT0 : 0<T := by linarith
  have hpoint (x : Space) : ‖remainder χ T d c n x‖≤errorBound N C D T c n x := by
    have hm := main_eq χ hT0.ne' d c n x
    have hp := CoupledPlusInteriorConsumer.compact_plus_eq (NormalizedDyadicWeight.cutoff n) χ T d c x
    change (2*I)*NormalizedDyadicWeight.plus χ T d c n x=_ at hp
    have he : (2*I)*remainder χ T d c n x=((NormalizedDyadicWeight.cutoff n).value x : ℂ)*
        (CoupledPlusInterior.transform χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x)-
          CoshLocalizedPlus.stationaryMain χ 0 0 T (firstVariable q x) (secondVariable q d x) (besselArgument c x)) := by
      unfold remainder
      linear_combination hp-hm
    have hn := congrArg norm he
    simp only [norm_mul,norm_ofNat,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] at hn
    by_cases hx : (NormalizedDyadicWeight.cutoff n).value x=0
    · simp only [hx,abs_zero,zero_mul,errorBound,zero_div] at hn ⊢
      linarith [norm_nonneg (remainder χ T d c n x)]
    have hxp : x ∈ positive := fun i => ((NormalizedDyadicWeight.cutoff n).lower_pos i).trans_le
      ((NormalizedDyadicWeight.cutoff n).support_lower x hx i)
    have hh := hb χ T (firstVariable q x) (secondVariable q d x) (besselArgument c x) hT
      (firstVariable_pos hxp) (secondVariable_pos hd hxp) (besselArgument_pos hc hxp)
    have hmul := mul_le_mul_of_nonneg_left hh (abs_nonneg ((NormalizedDyadicWeight.cutoff n).value x))
    rw [← hn] at hmul
    unfold errorBound
    rw [argument_eq n hx]
    linarith
  refine ⟨hpoint,fun ξ => ?_⟩
  apply (TriplePhaseFourierBounds.norm_fourier_le_L1 _ ξ).trans
  exact integral_mono ((continuous_remainder χ hT0 hd hc n).integrable_of_hasCompactSupport
    (compact_remainder χ T d c n)).norm (integrable_errorBound N C D T hc n) hpoint

lemma signedAmplitude_support {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale) :
    Function.support (signedAmplitude χ T d c s n) ⊆
      ProductMellin.box (fun i => DyadicPoisson.scales n i/2) (fun i => 2*DyadicPoisson.scales n i) := by
  intro x hx
  have hc : (NormalizedDyadicWeight.cutoff n).value x≠0 := by
    intro hh
    apply hx
    simp only [signedAmplitude,base_zero χ T d c n hh,mul_zero,zero_mul]
  have hv : DyadicPoisson.value n x≠0 := (mul_ne_zero_iff.mp hc).1
  exact DyadicPoisson.value_support n hv

/-- Apply the genuine spatial nonstationary theorem to the actual signed Bessel main amplitudes. -/
theorem exists_signed_main_bound (N : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T d c s : ℝ) (n : DyadicSeries.Scale)
      (m : Fin 3 → ℝ), 0<T → 0<d → 0<c → s^2=1 → s*m 0≤0 →
    ∀ B : ℝ, 0≤B →
      (∀ j≤N, ∀ y ∈ TriplePhaseIntegral.crossBox, ∀ u ∈ Icc (1/2 : ℝ) 2,
        ‖iteratedDeriv j (fun v => signedAmplitude χ T d c s n
          (DyadicRescale.scale n (TriplePhaseIntegral.point v y))) u‖≤B) →
      ‖𝓕 (oscillatoryMain s c (signedAmplitude χ T d c s n)) (frequency c m)‖ ≤
        C*NormalizedMinusEstimate.volumeScale n*B*
          (|c|/(2*Real.pi*Real.sqrt (NormalizedMinusEstimate.volumeScale n)))^N := by
  obtain ⟨C,hC,hb⟩ := exists_fourier_nonstationary_bound N
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c s n m hT hd hc hsign hm B hB haB
  exact hb s c m n hsign hc.ne' hm _ (contDiff_signedAmplitude χ hT hd hc s n)
    (signedAmplitude_support χ T d c s n) B hB haB

end DirichletWeylBound.TriplePhaseCoshMain
