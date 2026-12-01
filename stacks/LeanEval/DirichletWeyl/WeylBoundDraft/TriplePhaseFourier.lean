module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicFourierRescale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff FourierTransform RealInnerProductSpace
namespace DirichletWeylBound.TriplePhaseFourier
open ProductMellin TriplePhaseGeometry TriplePhaseIntegral

/-- The signed oscillatory term occurring after the actual plus-Bessel stationary expansion. -/
def oscillatoryMain (s c : ℝ) (a : Vector → ℂ) (x : Vector) : ℂ :=
  exp ((I*((2*Real.pi/c : ℝ) : ℂ))*((2*s*height x : ℝ) : ℂ))*a x

def frequency (c : ℝ) (m : Fin 3 → ℝ) : Vector := WithLp.toLp 2 (fun i => m i/c)

lemma fourier_eq_integral (s c : ℝ) (m : Fin 3 → ℝ) (a : Vector → ℂ) :
    𝓕 (oscillatoryMain s c a) (frequency c m)=TriplePhaseIntegral.integral s 1 c m a := by
  rw [Real.fourier_eq',TriplePhaseIntegral.integral]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [oscillatoryMain,smul_eq_mul,← mul_assoc,← Complex.exp_add]
  congr 2
  simp [phase,frequency,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_succ]
  ring

lemma phase_scale (s : ℝ) (m : Fin 3 → ℝ) (d : DyadicSeries.Scale) (u : Vector) :
    phase s m (DyadicRescale.scale d u)=
      phase (s*Real.sqrt (NormalizedMinusEstimate.volumeScale d)) (fun i => m i*DyadicPoisson.scales d i) u := by
  unfold phase height
  rw [DyadicRescale.product_scale,Real.sqrt_mul (NormalizedMinusEstimate.volumeScale_pos d).le]
  simp only [Fin.sum_univ_succ,DyadicRescale.scale_apply]
  ring

/-- Exact anisotropic volume Jacobian and all three frequency scale factors. -/
lemma integral_scale (s c : ℝ) (m : Fin 3 → ℝ) (d : DyadicSeries.Scale) (a : Vector → ℂ) :
    TriplePhaseIntegral.integral s 1 c m a = (NormalizedMinusEstimate.volumeScale d : ℂ)*
      TriplePhaseIntegral.integral s (Real.sqrt (NormalizedMinusEstimate.volumeScale d)) c
        (fun i => m i*DyadicPoisson.scales d i) (fun u => a (DyadicRescale.scale d u)) := by
  unfold TriplePhaseIntegral.integral
  rw [DyadicFourierRescale.integral_scale d]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with u
  rw [mul_one,phase_scale]

lemma support_scaled {a : Vector → ℂ} (d : DyadicSeries.Scale)
    (hs : Function.support a ⊆ box (fun i => DyadicPoisson.scales d i/2) (fun i => 2*DyadicPoisson.scales d i)) :
    Function.support (fun u => a (DyadicRescale.scale d u)) ⊆ unitBox := by
  intro u hu i
  have h := hs hu i
  have hp := DyadicPoisson.scales_pos d i
  change DyadicPoisson.scales d i/2 ≤ DyadicPoisson.scales d i*u i ∧
    DyadicPoisson.scales d i*u i ≤ 2*DyadicPoisson.scales d i at h
  constructor <;> nlinarith [h.1,h.2]

/-- Actual Fourier nonstationarity on every genuine dyadic box, including the spatial volume scale. -/
theorem exists_fourier_nonstationary_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ s c : ℝ, ∀ m : Fin 3 → ℝ, ∀ d : DyadicSeries.Scale, s^2=1 → c≠0 → s*m 0≤0 →
    ∀ a : Vector → ℂ, ContDiff ℝ ∞ a →
      Function.support a ⊆ box (fun i => DyadicPoisson.scales d i/2) (fun i => 2*DyadicPoisson.scales d i) →
    ∀ B : ℝ, 0≤B →
      (∀ j≤n, ∀ y ∈ crossBox, ∀ u ∈ Icc (1/2 : ℝ) 2,
        ‖iteratedDeriv j (fun v => a (DyadicRescale.scale d (point v y))) u‖≤B) →
      ‖𝓕 (oscillatoryMain s c a) (frequency c m)‖ ≤
        C*NormalizedMinusEstimate.volumeScale d*B*(|c|/(2*Real.pi*Real.sqrt (NormalizedMinusEstimate.volumeScale d)))^n := by
  obtain ⟨C,hC,hCb⟩ := exists_nonstationary_bound n
  refine ⟨C,hC,?_⟩
  intro s c m d hsign hc hm a ha hs B hB hb
  have hv := NormalizedMinusEstimate.volumeScale_pos d
  have hsm : s*(m 0*DyadicPoisson.scales d 0)≤0 := by
    rw [← mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg hm (DyadicPoisson.scales_pos d 0).le
  have hscale : ContDiff ℝ ∞ (DyadicRescale.scale d) := by
    have he : DyadicRescale.scale d=(DyadicFourierRescale.scaleMap d : Vector → Vector) :=
      (funext (DyadicFourierRescale.scaleMap_apply d)).symm
    rw [he]
    exact (DyadicFourierRescale.scaleMap d).contDiff
  rw [fourier_eq_integral,integral_scale s c m d,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hv]
  have hh := hCb s (Real.sqrt (NormalizedMinusEstimate.volumeScale d)) c
    (fun i => m i*DyadicPoisson.scales d i) hsign (Real.sqrt_pos.mpr hv) hc hsm
    (fun u => a (DyadicRescale.scale d u)) (ha.comp hscale) (support_scaled d hs) B hB hb
  exact (mul_le_mul_of_nonneg_left hh hv.le).trans_eq (by ring)

end DirichletWeylBound.TriplePhaseFourier
