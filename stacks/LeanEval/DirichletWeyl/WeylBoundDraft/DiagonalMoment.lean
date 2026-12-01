module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DiagonalWeightSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralTestMoments
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.DiagonalMoment

open Complex MeasureTheory Set DiagonalWeightSum SpectralTest

/-- Positive-real-part Gamma factors vary continuously with all parameters. -/
theorem continuous_gammaFactor_comp {X : Type*} [TopologicalSpace X] {q : ℕ}
    (χ : DirichletCharacter ℂ q) (f : X → ℂ) (hf : Continuous f)
    (hfpos : ∀ x, 0 < (f x).re) : Continuous (fun x => χ.gammaFactor (f x)) := by
  have hg : ContinuousOn χ.gammaFactor {z : ℂ | 0 < z.re} := fun z hz =>
    (AFEWeight.differentiableAt_gammaFactor χ hz).continuousAt.continuousWithinAt
  exact hg.comp_continuous hf hfpos

/-- The fixed positive-line integrand is jointly continuous in height and integration parameter. -/
theorem continuous_weight_integrand {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    {y : ℝ} (hy : 0 < y) :
    Continuous (fun p : ℝ × ℝ => GL2AFEWeight.integrand χ j p.1 y (AFEWeight.line 2 p.2)) := by
  have hg (e : ℝ) : Continuous (fun p : ℝ × ℝ =>
      χ.gammaFactor (AFEWeight.criticalPoint (e*p.1) + AFEWeight.line 2 p.2)) :=
    continuous_gammaFactor_comp χ _ (by unfold AFEWeight.criticalPoint AFEWeight.line; fun_prop)
      (by intro p; simp [AFEWeight.criticalPoint, AFEWeight.line]; norm_num)
  have hd (e : ℝ) : Continuous (fun p : ℝ × ℝ =>
      χ.gammaFactor (AFEWeight.criticalPoint (e*p.1))) :=
    continuous_gammaFactor_comp χ _ (by unfold AFEWeight.criticalPoint; fun_prop)
      (by intro p; norm_num [AFEWeight.criticalPoint])
  have hp : Continuous (fun p : ℝ × ℝ => GL2AFEWeight.pairRatio χ p.1 (AFEWeight.line 2 p.2)) := by
    have hh := ((hg 1).div (hd 1) (fun p => AFEWeight.gammaFactor_critical_ne_zero χ _)).mul
      ((hg (-1)).div (hd (-1)) (fun p => AFEWeight.gammaFactor_critical_ne_zero χ _))
    convert hh using 1
    funext p
    simp only [GL2AFEWeight.pairRatio, Pi.mul_apply, Pi.div_apply, one_mul, neg_one_mul]
  have hc : Continuous (fun p : ℝ × ℝ => (y : ℂ) ^ (-AFEWeight.line 2 p.2)) :=
    (by unfold AFEWeight.line; fun_prop : Continuous (fun p : ℝ × ℝ => -AFEWeight.line 2 p.2)).const_cpow
      (Or.inl (by exact_mod_cast hy.ne'))
  unfold GL2AFEWeight.integrand
  exact ((hc.mul (hp.pow j)).mul (by unfold AFEWeight.line; fun_prop)).div
    (by unfold AFEWeight.line; fun_prop) (by intro p h; have := congrArg Complex.re h; norm_num [AFEWeight.line] at this)

/-- Measurability concerns the actual Bochner integral defining the GL2 weight. -/
theorem measurable_weight {q : ℕ} (χ : DirichletCharacter ℂ q) (j : ℕ)
    {y : ℝ} (hy : 0 < y) : Measurable (fun t : ℝ => GL2AFEWeight.weight χ j t y) := by
  have h := (continuous_weight_integrand χ j hy).stronglyMeasurable.integral_prod_right' (ν := volume)
  unfold GL2AFEWeight.weight VerticalContour.verticalIntegral
  exact measurable_const.mul h.measurable

theorem measurable_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (p : ℕ × ℕ × ℕ) : Measurable (fun t : ℝ => term χ t p) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hd := index_pos p.1
  have hn := index_pos p.2.1
  have hr := index_pos p.2.2
  exact (measurable_const.mul (measurable_weight χ 1 (by positivity)).norm).mul
    (measurable_weight χ 2 (by positivity)).norm

theorem measurable_diagonalSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Measurable (diagonalSum χ) := Measurable.tsum (measurable_term χ)

theorem diagonalSum_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    0 ≤ diagonalSum χ t := tsum_nonneg (term_nonneg χ t)

/-- A measurable nonnegative test with one extra height moment controls the diagonal integral. -/
theorem exists_tested_bound (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (f : ℝ → ℝ), AEStronglyMeasurable f → (∀ u, 0 ≤ f u) →
      Integrable (fun u => f u * (1 + |u|) ^ (1 + η)) →
      Integrable (fun u => f u * |u| * diagonalSum χ u) ∧
      (∫ u, f u * |u| * diagonalSum χ u) ≤
        A * (q : ℝ) ^ η * ∫ u, f u * (1 + |u|) ^ (1 + η) := by
  obtain ⟨A, hA, hbound⟩ := exists_diagonalSum_bound η hη
  refine ⟨A, hA, ?_⟩
  intro q inst χ f hf hf0 hi
  have hpoint (u : ℝ) : f u * |u| * diagonalSum χ u ≤
      (A * (q : ℝ) ^ η) * (f u * (1 + |u|) ^ (1 + η)) := by
    calc
      _ ≤ f u * (1 + |u|) * (A * ((q : ℝ) * (1 + |u|)) ^ η) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (by linarith : |u| ≤ 1 + |u|) (hf0 u))
          (hbound q χ u) (diagonalSum_nonneg χ u) (mul_nonneg (hf0 u) (by positivity))
      _ = _ := by
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ q) (by positivity),
          Real.rpow_add (by positivity : 0 < 1 + |u|), Real.rpow_one]
        ring
  have hmaj := hi.const_mul (A * (q : ℝ) ^ η)
  have hint : Integrable (fun u => f u * |u| * diagonalSum χ u) := by
    apply hmaj.mono' ((hf.mul continuous_abs.aestronglyMeasurable).mul
      (measurable_diagonalSum χ).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun u => by
      change ‖f u * |u| * diagonalSum χ u‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hf0 u) (abs_nonneg u)) (diagonalSum_nonneg χ u))]
      exact hpoint u
  refine ⟨hint, (integral_mono hint hmaj hpoint).trans_eq ?_⟩
  exact integral_const_mul _ _

/-- The tested low diagonal contribution, including its spectral |u| factor. -/
noncomputable def lowMoment {q : ℕ} (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  ∫ u : ℝ, ‖lowTest T (u : ℂ)‖ * |u| * diagonalSum χ u

/-- The tested short diagonal contribution, including its spectral |u| factor. -/
noncomputable def shortMoment {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ : ℝ) : ℝ :=
  ∫ u : ℝ, ‖shortTest T Δ (u : ℂ)‖ * |u| * diagonalSum χ u

/-- Low-test absolute diagonal moments are integrable and have the expected T^(2+η) bound. -/
theorem exists_low_diagonal_bound (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),
      1 ≤ T →
      Integrable (fun u : ℝ => ‖lowTest T (u : ℂ)‖ * |u| * diagonalSum χ u) ∧
      lowMoment χ T ≤ C * (q : ℝ) ^ η * T ^ (2 + η) := by
  obtain ⟨A, hA, ha⟩ := exists_tested_bound η hη
  obtain ⟨B, hB, hb⟩ := SpectralTestMoments.exists_low_moment_bound
  refine ⟨A*B, mul_pos hA hB, ?_⟩
  intro q inst χ T hT
  obtain ⟨hi, hbi⟩ := hb T (1+η) hT (by linarith) (by linarith)
  have hc : Continuous (fun u : ℝ => ‖lowTest T (u : ℂ)‖) :=
    ((differentiable_lowTest T).continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨hint, hbound⟩ := ha q χ _ hc.aestronglyMeasurable (fun u => norm_nonneg _) hi
  refine ⟨hint, hbound.trans ?_⟩
  calc
    _ ≤ (A * (q : ℝ) ^ η) * (B * T ^ (1 + (1+η))) :=
      mul_le_mul_of_nonneg_left hbi (by positivity)
    _ = _ := by rw [show 1 + (1+η) = 2+η by ring]; ring

/-- Short-test absolute diagonal moments retain the precise dilation and center dependence. -/
theorem exists_short_diagonal_bound (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T Δ : ℝ),
      0 < Δ →
      Integrable (fun u : ℝ => ‖shortTest T Δ (u : ℂ)‖ * |u| * diagonalSum χ u) ∧
      shortMoment χ T Δ ≤ C * (q : ℝ) ^ η * Δ * (1 + |T| + Δ) ^ (1+η) := by
  obtain ⟨A, hA, ha⟩ := exists_tested_bound η hη
  obtain ⟨B, hB, hb⟩ := SpectralTestMoments.exists_short_moment_bound
  refine ⟨A*B, mul_pos hA hB, ?_⟩
  intro q inst χ T Δ hΔ
  obtain ⟨hi, hbi⟩ := hb T Δ (1+η) hΔ (by linarith) (by linarith)
  have hc : Continuous (fun u : ℝ => ‖shortTest T Δ (u : ℂ)‖) := by
    have hh (b : ℝ) : Continuous (fun u : ℝ => 1 / Real.cosh ((u-b)/Δ)) :=
      continuous_const.div (Real.continuous_cosh.comp (by fun_prop)) (fun u => (Real.cosh_pos _).ne')
    convert (hh T).add (hh (-T)) using 1
    funext u
    rw [norm_shortTest_real]
    simp only [Pi.add_apply, sub_neg_eq_add]
  obtain ⟨hint, hbound⟩ := ha q χ _ hc.aestronglyMeasurable (fun u => norm_nonneg _) hi
  refine ⟨hint, hbound.trans ?_⟩
  calc
    _ ≤ (A * (q : ℝ) ^ η) * (B * Δ * (1 + |T| + Δ) ^ (1+η)) :=
      mul_le_mul_of_nonneg_left hbi (by positivity)
    _ = _ := by ring

/-- A short window of an arbitrarily small positive power gives the diagonal ε-loss bound. -/
theorem exists_short_subpower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),
      1 ≤ T → shortMoment χ T (T ^ ε₀) ≤ C * (q : ℝ) ^ ε * T ^ (1 + ε) := by
  let θ : ℝ := min (ε / 4) (1 / 4)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ1 : θ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hθε : θ ≤ ε := (min_le_left _ _).trans (by linarith)
  have hθ2 : 2*θ ≤ ε := by have := min_le_left (ε/4) (1/4); dsimp [θ]; linarith
  obtain ⟨A, hA, ha⟩ := exists_short_diagonal_bound θ hθ hθ1
  refine ⟨θ, hθ, A * (3 : ℝ) ^ (1+θ), mul_pos hA (by positivity), ?_⟩
  intro q inst χ T hT
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hΔ : 0 < T ^ θ := Real.rpow_pos_of_pos hT0 _
  have hΔT : T ^ θ ≤ T := by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hT hθ1
  have hqpow : (q : ℝ) ^ θ ≤ (q : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hq hθε
  have hTp : T ^ (1+2*θ) ≤ T ^ (1+ε) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  calc
    shortMoment χ T (T ^ θ) ≤ A * (q : ℝ) ^ θ * T ^ θ * (1 + |T| + T ^ θ) ^ (1+θ) :=
      (ha q χ T (T ^ θ) hΔ).2
    _ ≤ A * (q : ℝ) ^ ε * T ^ θ * (3*T) ^ (1+θ) := by
      rw [abs_of_pos hT0]
      gcongr
      linarith
    _ = (A * (3 : ℝ) ^ (1+θ)) * (q : ℝ) ^ ε * T ^ (1+2*θ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hT0.le]
      rw [show 1+2*θ = θ+(1+θ) by ring, Real.rpow_add hT0 θ (1+θ)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hTp (by positivity)

end DirichletWeylBound.DiagonalMoment
