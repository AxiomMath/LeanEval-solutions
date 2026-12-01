module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFESeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.AFETail
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShiftedPolynomialFourth

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.AFEPrimitiveFourth

open Complex MeasureTheory AFESeries CompletedKernel
open DirichletPolynomialConvolution ShiftedPolynomialFourth

/-- The exact two-series AFE transfers a common truncation error to a finite-sum bound. -/
theorem norm_LFunction_le_truncated {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχne : χ ≠ 1)
    (t : ℝ) (N : ℕ) (E : ℝ)
    (hplus : ‖weightedSeries χ t - smoothPolynomial χ t N‖ ≤ E)
    (hminus : ‖weightedSeries χ⁻¹ (-t) - smoothPolynomial χ⁻¹ (-t) N‖ ≤ E) :
    ‖χ.LFunction (centralPoint t)‖ ≤
      ‖smoothPolynomial χ t N‖ + ‖smoothPolynomial χ⁻¹ (-t) N‖ + 2 * E := by
  rw [LFunction_eq_two_series χ hχ hχne t]
  have hp : ‖weightedSeries χ t‖ ≤ ‖smoothPolynomial χ t N‖ + E := by
    have h := norm_add_le (weightedSeries χ t - smoothPolynomial χ t N) (smoothPolynomial χ t N)
    rw [sub_add_cancel] at h
    linarith
  have hm : ‖weightedSeries χ⁻¹ (-t)‖ ≤ ‖smoothPolynomial χ⁻¹ (-t) N‖ + E := by
    have h := norm_add_le (weightedSeries χ⁻¹ (-t) - smoothPolynomial χ⁻¹ (-t) N)
      (smoothPolynomial χ⁻¹ (-t) N)
    rw [sub_add_cancel] at h
    linarith
  have h := norm_add_le (weightedSeries χ t) (centralRootFactor χ t * weightedSeries χ⁻¹ (-t))
  rw [norm_mul, norm_centralRootFactor χ hχ, one_mul] at h
  linarith

/-- Three-term fourth-power inequality with its exact finite-dimensional constant. -/
theorem fourth_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have ha := WeightedFourth.fourth_tangent a ((a + b + c) / 3)
  have hb := WeightedFourth.fourth_tangent b ((a + b + c) / 3)
  have hc := WeightedFourth.fourth_tangent c ((a + b + c) / 3)
  nlinarith

/-- A finite nonnegative subfamily is bounded by the full family, also after injection. -/
theorem sum_subtype_comp_le {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (g : α → ℝ) (hg : ∀ x, 0 ≤ g x)
    (e : {x // p x} → α) (he : Function.Injective e) :
    (∑ x : {x // p x}, g (e x)) ≤ ∑ x : α, g x := by
  classical
  exact Finset.sum_le_sum_of_injOn (s := Finset.univ) (t := Finset.univ) e
    he.injOn (Finset.subset_univ _) (fun _ _ => le_rfl) (fun x _ _ => hg x)

/-- Integrating a reflected function over a symmetric interval leaves its integral unchanged. -/
theorem integral_neg_symmetric (f : ℝ → ℝ) (T : ℝ) :
    (∫ t in -T..T, f (-t)) = ∫ t in -T..T, f t := by
  rw [intervalIntegral.integral_comp_neg]
  simp

/-- Sum an integrable nonnegative two-piece fourth-power majorant over any subfamily. -/
theorem family_fourth_transfer {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] (e : {x // p x} → α) (he : Function.Injective e)
    (T : ℝ) (hT : 0 ≤ T) (J : α → ℝ → ℝ)
    (hJ0 : ∀ x t, 0 ≤ J x t) (hJi : ∀ x, IntervalIntegrable (J x) volume (-T) T)
    (B E : ℝ) (hB : 0 ≤ B) (hE : 0 ≤ E) (F : {x // p x} → ℝ → ℂ)
    (hF : ∀ x t, t ∈ Set.Icc (-T) T →
      ‖F x t‖ ^ 4 ≤ B * (J x.1 t + J (e x) (-t)) + E) :
    (∑ x : {x // p x}, ∫ t in -T..T, ‖F x t‖ ^ 4) ≤
      2 * B * (∑ x : α, ∫ t in -T..T, J x t) + (Fintype.card α : ℝ) * (2 * T * E) := by
  have hab : -T ≤ T := by linarith
  have hJni (x : α) : IntervalIntegrable (fun t => J x (-t)) volume (-T) T := by
    have h := (hJi x).comp_mul_left (c := (-1 : ℝ))
    simpa only [div_neg, div_one, neg_neg, neg_one_mul] using h.symm
  have hpoint (x : {x // p x}) : (∫ t in -T..T, ‖F x t‖ ^ 4) ≤
      B * ((∫ t in -T..T, J x.1 t) + (∫ t in -T..T, J (e x) t)) + 2 * T * E := by
    calc
      _ ≤ ∫ t in -T..T, B * (J x.1 t + J (e x) (-t)) + E := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
          ((((hJi x.1).add (hJni (e x))).const_mul B |>.add intervalIntegrable_const).1)
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact hF x t ⟨ht.1.le, ht.2⟩
      _ = _ := by
        rw [intervalIntegral.integral_add (((hJi x.1).add (hJni (e x))).const_mul B)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hJi x.1) (hJni (e x)), integral_neg_symmetric]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
  have hg (x : α) : 0 ≤ ∫ t in -T..T, J x t :=
    intervalIntegral.integral_nonneg hab (fun t _ => hJ0 x t)
  have hsum₁ := sum_subtype_comp_le p (fun x => ∫ t in -T..T, J x t) hg
    Subtype.val Subtype.val_injective
  have hsum₂ := sum_subtype_comp_le p (fun x => ∫ t in -T..T, J x t) hg e he
  have hcard : (Fintype.card {x // p x} : ℝ) ≤ Fintype.card α := by
    exact_mod_cast Fintype.card_subtype_le p
  calc
    _ ≤ ∑ x : {x // p x}, (B * ((∫ t in -T..T, J x.1 t) +
        (∫ t in -T..T, J (e x) t)) + 2 * T * E) := Finset.sum_le_sum fun x _ => hpoint x
    _ = B * ((∑ x : {x // p x}, ∫ t in -T..T, J x.1 t) +
        (∑ x : {x // p x}, ∫ t in -T..T, J (e x) t)) +
        (Fintype.card {x // p x} : ℝ) * (2 * T * E) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hsum₁ hsum₂) hB,
        mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * T * E by positivity)]

end DirichletWeylBound.AFEPrimitiveFourth
