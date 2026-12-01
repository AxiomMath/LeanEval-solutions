module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortUniformScales
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicInverseScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ShortUniformSeminorm
open Complex MeasureTheory Set CoupledPoissonWeight
open DyadicPoisson DyadicRescale NormalizedMinusEstimate ShortUniformRescale ShortUniformScales
open scoped ContDiff

lemma positive_scales {q : ℕ} [NeZero q] {d : ℝ} (hd : 0 < d) (n : DyadicSeries.Scale) :
    0 < firstScale q n ∧ 0 < secondScale q d n := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  constructor
  · exact div_pos (scales_pos n 0) hq
  · exact div_pos (mul_pos (mul_pos (pow_pos hd 2) (scales_pos n 1)) (scales_pos n 2)) (pow_pos hq 2)

lemma weight_eq_pullback {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ)
    (n : DyadicSeries.Scale) (b : Bool) :
    ShortDyadicWeight.weight χ T Δ d c n b = (Real.sqrt (volumeScale n) : ℂ)⁻¹ •
      (ShortUniformIntegral.unit χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c) b ∘
        DyadicInverseScale.inverse n) := by
  funext x
  simpa only [DyadicInverseScale.scale_inverse,Pi.smul_apply,smul_eq_mul,Function.comp_apply] using
    weight_scale χ T Δ d c n b (DyadicInverseScale.inverse n x)

lemma weight_derivative_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    {Δ d c R : ℝ} (hΔ : 0 < Δ) (hd : 0 < d) (hR : 1 ≤ R)
    (n : DyadicSeries.Scale) (hXl : R⁻¹ ≤ argumentScale n c) (hXu : argumentScale n c ≤ R)
    (b : Bool) (k : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ k (ShortDyadicWeight.weight χ T Δ d c n b) x‖ ≤
      ‖iteratedFDeriv ℝ k (ShortUniformIntegral.unit χ T Δ (firstScale q n) (secondScale q d n)
        (argumentScale n c) b) (DyadicInverseScale.inverse n x)‖ := by
  obtain ⟨hY₁,hY₂⟩ := positive_scales (q := q) hd n
  have hs := ShortUniformIntegral.smooth_unit χ T hΔ hR hXl hXu hY₁ hY₂ b
  rw [weight_eq_pullback,iteratedFDeriv_const_smul_apply
    ((hs.comp (DyadicInverseScale.inverse n).contDiff).of_le (by simp)).contDiffAt,norm_smul]
  have hnorm : ‖(Real.sqrt (volumeScale n) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ (sqrt_volume_one n)
  exact (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
    (DyadicInverseScale.derivative_comp_bound hs k n x)

/-- Parameter-uniform seminorms of the literal original short dyadic weight. -/
theorem exists_bound (L : ℝ) (hL : 0 ≤ L) (k : ℕ) : ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ d c : ℝ) (n : DyadicSeries.Scale),
      1 ≤ T → 1 ≤ Δ → Δ^2 ≤ T → 0 < d → 1 ≤ c → c ≤ ((q:ℝ)*T)^L →
      (∀ i, scales n i ≤ ((q:ℝ)*T)^L) → ∀ (b : Bool) (x : Space),
        ‖iteratedFDeriv ℝ k (ShortDyadicWeight.weight χ T Δ d c n b) x‖ ≤ C*((q:ℝ)*T)^A := by
  obtain ⟨C,hC,hb⟩ := ShortUniformIntegral.unit_deriv_bound k
  refine ⟨C,3*L*(2*k+1)+(k+3),hC,by positivity,?_⟩
  intro q _ χ T Δ d c n hT hΔ hDT hd hc hcQ hn b x
  have hQ := qT_one (q := q) hT
  have hR := radius_one hQ hL
  obtain ⟨hXl,hXu⟩ := argument_bounds hQ hL hc hcQ n hn
  obtain ⟨hY₁,hY₂⟩ := positive_scales (q := q) hd n
  apply (weight_derivative_le χ T (zero_lt_one.trans_le hΔ) hd hR n hXl hXu b k x).trans
  apply (hb q χ T Δ _ _ _ _ hΔ hDT hR hXl hXu hY₁ hY₂ b _).trans
  calc
    _ = C*((((q:ℝ)*T)^(3*L))^(2*k+1)*T^(k+3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (combine_powers hQ (zero_le_one.trans hT) (height_le (q := q) hT) k) hC.le

end DirichletWeylBound.ShortUniformSeminorm
