module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedMinusEstimate
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NormalizedMinusFourier

open Complex MeasureTheory Set CoupledPoissonWeight DyadicPoisson NormalizedMinusEstimate
open scoped FourierTransform

theorem supportBox_eq_preimage (n : DyadicSeries.Scale) : supportBox n =
    WithLp.ofLp ⁻¹' Icc (fun i => scales n i/2) (fun i => 2*scales n i) := by
  ext x
  simp only [supportBox,mem_ofPred_eq,mem_preimage,mem_Icc,Pi.le_def]
  exact forall_and

theorem volume_supportBox (n : DyadicSeries.Scale) :
    (volume (supportBox n)).toReal = (27/8:ℝ)*volumeScale n := by
  rw [supportBox_eq_preimage,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi_toReal]
  · simp only [Fin.prod_univ_three,volumeScale]
    ring
  · intro i
    have h := scales_pos n i
    linarith

theorem minus_support {q : ℕ} (χ : DirichletCharacter ℂ q) (T d c : ℝ)
    (n : DyadicSeries.Scale) : Function.support (NormalizedDyadicWeight.minus χ T d c n) ⊆ supportBox n := by
  intro x hx
  have hn : value n x ≠ 0 := by
    intro hz
    apply hx
    unfold NormalizedDyadicWeight.minus
    rw [NormalizedDyadicWeight.integrated_eq_div_sqrt]
    change DyadicPoisson.minus χ T d c n x / _ = 0
    rw [DyadicMinusBound.minus_eq,hz,Complex.ofReal_zero,zero_mul,zero_div]
  exact fun i => value_support n hn i

/-- The actual normalized minus kernel has the expected square-root-volume L1 bound. -/
theorem exists_integral_norm_minus_bound (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c → 1 ≤ argumentScale n c →
      (∫ x : Space, ‖NormalizedDyadicWeight.minus χ T d c n x‖) ≤
        C*Real.sqrt (volumeScale n)*T^3*(1+argumentScale n c/T)^(-A) := by
  obtain ⟨C,hC,hbound⟩ := exists_normalized_minus_decay A hA
  refine ⟨(27/8)*C,by positivity,?_⟩
  intro q _ χ T d c n hT hd hc hX
  have hT0 : 0 < T := by linarith
  let K := C*T^3/Real.sqrt (volumeScale n)*(1+argumentScale n c/T)^(-A)
  have hi : Integrable (fun x => ‖NormalizedDyadicWeight.minus χ T d c n x‖) :=
    (NormalizedDyadicWeight.minusSchwartz χ hT0 hd hc n).integrable.norm
  have hs := isCompact_supportBox n
  have hsupport : Function.support (fun x => ‖NormalizedDyadicWeight.minus χ T d c n x‖) ⊆ supportBox n := by
    intro x hx
    apply minus_support χ T d c n
    simpa only [Function.mem_support,norm_ne_zero_iff] using hx
  calc
    _ = ∫ x in supportBox n, ‖NormalizedDyadicWeight.minus χ T d c n x‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => Function.notMem_support.mp (fun hn => hx (hsupport hn)))).symm
    _ ≤ ∫ _x : Space in supportBox n, K := by
      apply setIntegral_mono_on hi.integrableOn (integrableOn_const hs.measure_lt_top.ne) hs.measurableSet
      intro x _
      exact hbound q χ T d c n hT hd hc hX x
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul]
      change (volume (supportBox n)).toReal * K = _
      rw [volume_supportBox]
      dsimp [K]
      have hsqrt := Real.sq_sqrt (volumeScale_pos n).le
      have hS : Real.sqrt (volumeScale n) ≠ 0 := (Real.sqrt_pos.mpr (volumeScale_pos n)).ne'
      field_simp
      nlinarith [sq_nonneg (Real.sqrt (volumeScale n))]

/-- Uniform Fourier bound for every real frequency, with the original Mathlib normalization. -/
theorem exists_fourier_minus_bound (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c → 1 ≤ argumentScale n c →
      ∀ ξ : Space, ‖𝓕 (NormalizedDyadicWeight.minus χ T d c n) ξ‖ ≤
        C*Real.sqrt (volumeScale n)*T^3*(1+argumentScale n c/T)^(-A) := by
  obtain ⟨C,hC,hbound⟩ := exists_integral_norm_minus_bound A hA
  refine ⟨C,hC,?_⟩
  intro q _ χ T d c n hT hd hc hX ξ
  exact (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ ξ).trans
    (hbound q χ T d c n hT hd hc hX)

end DirichletWeylBound.NormalizedMinusFourier
