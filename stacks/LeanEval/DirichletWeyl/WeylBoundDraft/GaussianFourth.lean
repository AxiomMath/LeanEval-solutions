module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DirichletFourthMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianAssembly

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GaussianFourth

open Complex MeasureTheory

/-- A polynomial symmetric-interval bound controls the actual Gaussian average at every scale. -/
theorem scaled_gaussian_bound (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), Continuous f → (∀ u, 0 ≤ f u) →
      ∀ A : ℝ, 0 ≤ A → (∀ R : ℝ, 1 ≤ R → (∫ u in -R..R, f u) ≤ A * R ^ a) →
      ∀ T : ℝ, 1 ≤ T →
        Integrable (fun u : ℝ => Real.exp (-((u / T) ^ 2)) * f u) ∧
        (∫ u : ℝ, Real.exp (-((u / T) ^ 2)) * f u) ≤ C * A * T ^ a := by
  obtain ⟨C, hC, hb⟩ := gaussian_integral_bound_of_polynomial_unit_bounds a ha
  refine ⟨C + 1, by positivity, ?_⟩
  intro f hf hf0 A hA hmoment T hT
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hTi : T ≠ 0 := hT0.ne'
  let g : ℝ → ℝ := fun u => f (T * u)
  have hg : Continuous g := hf.comp (continuous_const.mul continuous_id)
  have hunit (n : ℤ) : (∫ u in (n : ℝ)..(n : ℝ) + 1, g u) ≤
      (T⁻¹ * A * T ^ a) * (1 + |(n : ℝ)|) ^ a + 0 := by
    let R := T * (1 + |(n : ℝ)|)
    have hR : 1 ≤ R := hT.trans (le_mul_of_one_le_right hT0.le (by linarith [abs_nonneg (n : ℝ)]))
    have hcontain : (∫ u in T * (n : ℝ)..T * ((n : ℝ) + 1), f u) ≤ ∫ u in -R..R, f u := by
      apply intervalIntegral.integral_mono_interval
      · dsimp [R]; nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le (n : ℝ)) hT0.le]
      · nlinarith
      · dsimp [R]; nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (n : ℝ)) hT0.le]
      · exact Filter.Eventually.of_forall hf0
      · exact hf.intervalIntegrable _ _
    change (∫ u in (n : ℝ)..(n : ℝ) + 1, f (T*u)) ≤ _
    rw [intervalIntegral.integral_comp_mul_left f hTi, smul_eq_mul]
    calc
      _ ≤ T⁻¹ * (A * R ^ a) := mul_le_mul_of_nonneg_left (hcontain.trans (hmoment R hR)) (inv_nonneg.mpr hT0.le)
      _ = _ := by rw [show R = T * (1 + |(n : ℝ)|) from rfl, Real.mul_rpow hT0.le (by positivity)]; ring
  obtain ⟨hgi, hgb⟩ := hb g hg (fun u => hf0 _) (T⁻¹ * A * T^a) 0 (by positivity) le_rfl hunit 0
  simp only [sub_zero, abs_zero, add_zero, Real.one_rpow, mul_one] at hgi hgb
  let F : ℝ → ℝ := fun u => Real.exp (-((u / T)^2)) * f u
  have hcomp (u : ℝ) : F (T*u) = Real.exp (-(u^2)) * g u := by dsimp [F,g]; congr 3; field_simp
  have hFi : Integrable F := (integrable_comp_mul_left_iff F hTi).mp (by simpa only [hcomp] using hgi)
  have he : (∫ u : ℝ, F u) = T * ∫ u : ℝ, Real.exp (-(u^2)) * g u := by
    have h := Measure.integral_comp_mul_left F T
    simp only [hcomp, smul_eq_mul, abs_of_pos (inv_pos.mpr hT0)] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hTi, one_mul]
  refine ⟨hFi, ?_⟩
  change (∫ u : ℝ, F u) ≤ _
  rw [he]
  calc
    _ ≤ T * (C * (T⁻¹ * A * T^a)) := mul_le_mul_of_nonneg_left hgb hT0.le
    _ = C * A * T^a := by field_simp
    _ ≤ (C+1)*A*T^a := by gcongr; linarith

/-- The genuine all-character fourth moment admits a Gaussian cutoff of width T. -/
theorem exists_gaussian_fourth_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T : ℝ), 1 ≤ T →
      Integrable (fun u : ℝ => Real.exp (-((u/T)^2)) *
        ∑ χ : DirichletCharacter ℂ q, ‖χ.LFunction (1/2 + I*u)‖^4) ∧
      (∫ u : ℝ, Real.exp (-((u/T)^2)) *
        ∑ χ : DirichletCharacter ℂ q, ‖χ.LFunction (1/2 + I*u)‖^4) ≤
          C * ((q : ℝ)*T)^(1+ε) := by
  obtain ⟨C, hC, hb⟩ := scaled_gaussian_bound (1+ε) (by linarith)
  obtain ⟨D, hD, hd⟩ := DirichletFourthMoment.allCharacterFourthBound ε hε
  refine ⟨C*D, mul_pos hC hD, ?_⟩
  intro q _ T hT
  let f : ℝ → ℝ := fun u => ∑ χ : DirichletCharacter ℂ q, ‖χ.LFunction (1/2 + I*u)‖^4
  have hf : Continuous f := continuous_finsetSum _ (fun χ _ => (Submission.AnalyticBasics.continuous_critical_norm χ).pow 4)
  have hf0 (u : ℝ) : 0 ≤ f u := Finset.sum_nonneg fun _ _ => by positivity
  have hbound (R : ℝ) (hR : 1 ≤ R) : (∫ u in -R..R, f u) ≤ (D*(q:ℝ)^(1+ε))*R^(1+ε) := by
    dsimp [f]
    rw [intervalIntegral.integral_finsetSum (fun χ _ => FourthMomentLift.intervalIntegrable_central_fourth χ _ _)]
    simpa only [Real.mul_rpow (Nat.cast_nonneg q) (by linarith : 0 ≤ R), mul_assoc] using hd q R hR
  obtain ⟨hi, hh⟩ := hb f hf hf0 (D*(q:ℝ)^(1+ε)) (by positivity) hbound T hT
  refine ⟨hi, hh.trans_eq ?_⟩
  rw [Real.mul_rpow (Nat.cast_nonneg q) (by linarith : 0 ≤ T)]
  ring

end DirichletWeylBound.GaussianFourth
