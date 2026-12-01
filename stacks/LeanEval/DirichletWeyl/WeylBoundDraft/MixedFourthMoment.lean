module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourthMomentLift

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.MixedFourthMoment

open Complex MeasureTheory

/-- The elementary four-factor arithmetic-geometric mean inequality. -/
theorem four_mul_le_fourth (a b c d : ℝ) :
    a * b * c * d ≤ (1 / 4 : ℝ) * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
    sq_nonneg (a * b - c * d)]

/-- A reusable finite-product version, valid for arbitrary real factors. -/
theorem prod_four_le_sum_fourth (f : Fin 4 → ℝ) :
    (∏ i : Fin 4, f i) ≤ (1 / 4 : ℝ) * ∑ i : Fin 4, (f i) ^ 4 := by
  simpa only [Fin.prod_univ_four, Fin.sum_univ_four] using
    four_mul_le_fourth (f 0) (f 1) (f 2) (f 3)

/-- Integrating the four-factor inequality requires only continuity on the finite interval. -/
theorem integral_prod_four_le (F : Fin 4 → ℝ → ℝ) (hF : ∀ i, Continuous (F i))
    (A B : ℝ) (hAB : A ≤ B) :
    (∫ t in A..B, ∏ i : Fin 4, F i t) ≤
      (1 / 4 : ℝ) * ∑ i : Fin 4, ∫ t in A..B, (F i t) ^ 4 := by
  have hp : Continuous (fun t => ∏ i : Fin 4, F i t) :=
    continuous_finsetProd _ (fun i _ => hF i)
  have hs : Continuous (fun t => (1 / 4 : ℝ) * ∑ i : Fin 4, (F i t) ^ 4) :=
    continuous_const.mul (continuous_finsetSum _ (fun i _ => (hF i).pow 4))
  calc
    _ ≤ ∫ t in A..B, (1 / 4 : ℝ) * ∑ i : Fin 4, (F i t) ^ 4 :=
      intervalIntegral.integral_mono_on hAB (hp.intervalIntegrable A B) (hs.intervalIntegrable A B)
        (fun t _ => prod_four_le_sum_fourth (fun i => F i t))
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      intro i _
      exact ((hF i).pow 4).intervalIntegrable A B

/-- The actual central L-function norm remains continuous after any real height shift. -/
theorem continuous_shifted_norm {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (v : ℝ) :
    Continuous (fun t : ℝ => ‖χ.LFunction (1 / 2 + I * ((t + v : ℝ) : ℂ))‖) :=
  (Submission.AnalyticBasics.continuous_critical_norm χ).comp (continuous_id.add continuous_const)

theorem intervalIntegrable_shifted_fourth {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (v A B : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖χ.LFunction (1 / 2 + I * ((t + v : ℝ) : ℂ))‖ ^ 4) volume A B :=
  ((continuous_shifted_norm χ v).pow 4).intervalIntegrable A B

/-- Every shifted interval fits in a common symmetric interval of sufficient radius. -/
theorem shifted_fourth_le_of_radius {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T v R : ℝ) (hT : 0 ≤ T) (hR : T + |v| ≤ R) :
    (∫ t in -T..T, ‖χ.LFunction (1 / 2 + I * ((t + v : ℝ) : ℂ))‖ ^ 4) ≤
      ∫ t in -R..R, ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4 := by
  rw [intervalIntegral.integral_comp_add_right
    (fun t => ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4) v]
  apply intervalIntegral.integral_mono_interval
  · linarith [neg_abs_le v]
  · linarith
  · linarith [le_abs_self v]
  · exact Filter.Eventually.of_forall fun _ => by positivity
  · exact FourthMomentLift.intervalIntegrable_central_fourth χ _ _

/-- Relabelling all characters by any equivalence leaves their fourth moment unchanged. -/
theorem sum_fourth_equiv {q : ℕ} [NeZero q]
    (τ : DirichletCharacter ℂ q ≃ DirichletCharacter ℂ q) (A B : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, ∫ t in A..B, ‖(τ χ).LFunction (1 / 2 + I * t)‖ ^ 4) =
      ∑ χ : DirichletCharacter ℂ q, ∫ t in A..B, ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4 :=
  τ.sum_comp (fun χ => ∫ t in A..B, ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4)

/-- Shift containment and character relabelling hold before imposing any moment hypothesis. -/
theorem sum_shifted_fourth_le_radius {q : ℕ} [NeZero q]
    (τ : DirichletCharacter ℂ q ≃ DirichletCharacter ℂ q)
    (T v R : ℝ) (hT : 0 ≤ T) (hR : T + |v| ≤ R) :
    (∑ χ : DirichletCharacter ℂ q,
      ∫ t in -T..T, ‖(τ χ).LFunction (1 / 2 + I * ((t + v : ℝ) : ℂ))‖ ^ 4) ≤
      ∑ χ : DirichletCharacter ℂ q, ∫ t in -R..R, ‖χ.LFunction (1 / 2 + I * t)‖ ^ 4 := by
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ∫ t in -R..R, ‖(τ χ).LFunction (1 / 2 + I * t)‖ ^ 4 :=
      Finset.sum_le_sum fun χ _ => shifted_fourth_le_of_radius (τ χ) T v R hT hR
    _ = _ := sum_fourth_equiv τ _ _

/-- An all-character fourth-moment bound uniformly controls any shifted character permutation. -/
theorem exists_shifted_fourth_bound (hfour : FourthMomentLift.AllCharacterFourthBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T → ∀ v : ℝ,
      ∀ τ : DirichletCharacter ℂ q ≃ DirichletCharacter ℂ q,
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in -T..T, ‖(τ χ).LFunction (1 / 2 + I * ((t + v : ℝ) : ℂ))‖ ^ 4) ≤
        C * ((q : ℝ) * (T + |v|)) ^ (1 + ε) := by
  obtain ⟨C, hC, hmoment⟩ := hfour ε hε
  refine ⟨C, hC, ?_⟩
  intro q _ T hT v τ
  exact (sum_shifted_fourth_le_radius τ T v (T + |v|) (by linarith) le_rfl).trans
    (hmoment q (T + |v|) (by linarith [abs_nonneg v]))

/-- The product of four shifted L-function norms is integrable on each finite interval. -/
theorem intervalIntegrable_mixed_product {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (v : Fin 4 → ℝ)
    (τ : Fin 4 → (DirichletCharacter ℂ q ≃ DirichletCharacter ℂ q)) (A B : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      ∏ i : Fin 4, ‖(τ i χ).LFunction (1 / 2 + I * ((t + v i : ℝ) : ℂ))‖) volume A B :=
  (continuous_finsetProd _ (fun i _ => continuous_shifted_norm (τ i χ) (v i))).intervalIntegrable A B

/-- The mixed fourth moment follows explicitly from the all-character fourth-moment input. -/
theorem exists_mixed_fourth_bound (hfour : FourthMomentLift.AllCharacterFourthBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      ∀ (v : Fin 4 → ℝ) (τ : Fin 4 → (DirichletCharacter ℂ q ≃ DirichletCharacter ℂ q)),
      (∑ χ : DirichletCharacter ℂ q, ∫ t in -T..T,
        ∏ i : Fin 4, ‖(τ i χ).LFunction (1 / 2 + I * ((t + v i : ℝ) : ℂ))‖) ≤
        C * ((q : ℝ) * (T + ∑ i : Fin 4, |v i|)) ^ (1 + ε) := by
  obtain ⟨C, hC, hmoment⟩ := hfour ε hε
  refine ⟨C, hC, ?_⟩
  intro q _ T hT v τ
  let R : ℝ := T + ∑ i : Fin 4, |v i|
  have hR : 1 ≤ R := by dsimp [R]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (v i))]
  have hshift (i : Fin 4) :
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in -T..T, ‖(τ i χ).LFunction (1 / 2 + I * ((t + v i : ℝ) : ℂ))‖ ^ 4) ≤
        C * ((q : ℝ) * R) ^ (1 + ε) := by
    apply (sum_shifted_fourth_le_radius (τ i) T (v i) R (by linarith) ?_).trans (hmoment q R hR)
    dsimp [R]
    have hv : |v i| ≤ ∑ j : Fin 4, |v j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
    linarith
  calc
    _ ≤ ∑ χ : DirichletCharacter ℂ q, (1 / 4 : ℝ) *
        ∑ i : Fin 4, ∫ t in -T..T, ‖(τ i χ).LFunction (1 / 2 + I * ((t + v i : ℝ) : ℂ))‖ ^ 4 := by
      apply Finset.sum_le_sum
      intro χ _
      exact integral_prod_four_le _ (fun i => continuous_shifted_norm (τ i χ) (v i)) _ _ (by linarith)
    _ = (1 / 4 : ℝ) * ∑ i : Fin 4, ∑ χ : DirichletCharacter ℂ q,
        ∫ t in -T..T, ‖(τ i χ).LFunction (1 / 2 + I * ((t + v i : ℝ) : ℂ))‖ ^ 4 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / 4 : ℝ) * ∑ _i : Fin 4, C * ((q : ℝ) * R) ^ (1 + ε) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hshift i) (by norm_num)
    _ = _ := by simp [R]

end DirichletWeylBound.MixedFourthMoment
