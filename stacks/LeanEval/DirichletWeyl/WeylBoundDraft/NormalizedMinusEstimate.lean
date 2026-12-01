module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NormalizedDyadicWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicMinusBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NormalizedMinusEstimate

open Complex MeasureTheory Set CoupledPoissonWeight DyadicPoisson

/-- Product of the three actual dyadic scales. -/
def volumeScale (n : DyadicSeries.Scale) : ℝ := scales n 0 * scales n 1 * scales n 2

def argumentScale (n : DyadicSeries.Scale) (c : ℝ) : ℝ := Real.sqrt (volumeScale n)/c

theorem volumeScale_pos (n : DyadicSeries.Scale) : 0 < volumeScale n :=
  mul_pos (mul_pos (scales_pos n 0) (scales_pos n 1)) (scales_pos n 2)

theorem support_positive (n : DyadicSeries.Scale) {x : Space} (hx : value n x ≠ 0) : x ∈ positive := by
  intro i
  exact (div_pos (scales_pos n i) (by norm_num : (0 : ℝ)<2)).trans_le (value_support n hx i).1

/-- A uniform lower square-root bound on the actual support. -/
theorem sqrt_scale_le (n : DyadicSeries.Scale) {x : Space} (hx : value n x ≠ 0) :
    Real.sqrt (volumeScale n) ≤ 4*Real.sqrt (x 0*x 1*x 2) := by
  have hp := support_positive n hx
  have hprod : volumeScale n/8 ≤ x 0*x 1*x 2 := by
    calc
      _ = (scales n 0/2)*(scales n 1/2)*(scales n 2/2) := by unfold volumeScale; ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul (value_support n hx 0).1 (value_support n hx 1).1
          (div_nonneg (scales_pos n 1).le (by norm_num)) (hp 0).le)
        (value_support n hx 2).1 (div_nonneg (scales_pos n 2).le (by norm_num))
        (mul_pos (hp 0) (hp 1)).le
  have hxprod : 0 ≤ x 0*x 1*x 2 := (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)).le
  have hN := Real.sq_sqrt (volumeScale_pos n).le
  have hxN := Real.sq_sqrt hxprod
  have hnx := Real.sqrt_nonneg (x 0*x 1*x 2)
  have hn := Real.sqrt_nonneg (volumeScale n)
  nlinarith

theorem argumentScale_le {c : ℝ} (hc : 0 < c) (n : DyadicSeries.Scale)
    {x : Space} (hx : value n x ≠ 0) : argumentScale n c ≤ besselArgument c x := by
  apply div_le_div_of_nonneg_right _ hc.le
  have hs := sqrt_scale_le n hx
  have hroot := Real.sqrt_nonneg (x 0*x 1*x 2)
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  nlinarith

/-- Genuine normalized minus weights have rapid decay at the dyadic Bessel-argument scale.
The constant is uniform in the conductor, character, all three scales and both AFE variables. -/
theorem exists_normalized_minus_decay (A : ℝ) (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T d c : ℝ)
      (n : DyadicSeries.Scale), 1 ≤ T → 0 < d → 0 < c → 1 ≤ argumentScale n c →
      ∀ x : Space, ‖NormalizedDyadicWeight.minus χ T d c n x‖ ≤
        C*T^3/Real.sqrt (volumeScale n)*(1+argumentScale n c/T)^(-A) := by
  obtain ⟨C,hC,hbound⟩ := DyadicMinusBound.exists_minus_decay A hA
  refine ⟨4*C,by positivity,?_⟩
  intro q _ χ T d c n hT hd hc hX x
  have hT0 : 0 < T := by linarith
  have hS : 0 < Real.sqrt (volumeScale n) := Real.sqrt_pos.mpr (volumeScale_pos n)
  by_cases hx : value n x = 0
  · have hz : NormalizedDyadicWeight.minus χ T d c n x = 0 := by
      unfold NormalizedDyadicWeight.minus
      rw [NormalizedDyadicWeight.integrated_eq_div_sqrt]
      change DyadicPoisson.minus χ T d c n x / _ = 0
      rw [DyadicMinusBound.minus_eq,hx,Complex.ofReal_zero,zero_mul,zero_div]
    rw [hz,norm_zero]
    positivity
  · have hp := support_positive n hx
    have harg := argumentScale_le hc n hx
    have hR : 0 < Real.sqrt (x 0*x 1*x 2) := Real.sqrt_pos.mpr (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2))
    have hsqrt : (Real.sqrt (x 0*x 1*x 2))⁻¹ ≤ 4/Real.sqrt (volumeScale n) := by
      rw [← one_div,div_le_div_iff₀ hR hS]
      simpa only [one_mul] using sqrt_scale_le n hx
    have hdecay : (1+besselArgument c x/T)^(-A) ≤ (1+argumentScale n c/T)^(-A) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
    have hb := hbound q χ T d c n x hT hd hc hp (hX.trans harg)
    change ‖CompactCoupledWeight.integrated (NormalizedDyadicWeight.cutoff n) χ T d c minusKernel x‖ ≤ _
    rw [NormalizedDyadicWeight.integrated_eq_div_sqrt,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hR,div_eq_mul_inv]
    change ‖DyadicPoisson.minus χ T d c n x‖ * (Real.sqrt (x 0*x 1*x 2))⁻¹ ≤ _
    calc
      _ ≤ (C*T^3*(1+argumentScale n c/T)^(-A))*(4/Real.sqrt (volumeScale n)) := by
        gcongr
        exact hb.trans (mul_le_mul_of_nonneg_left hdecay (by positivity))
      _ = _ := by ring

end DirichletWeylBound.NormalizedMinusEstimate
