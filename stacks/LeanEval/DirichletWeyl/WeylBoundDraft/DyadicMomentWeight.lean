module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.DyadicMomentWeight
open MeasureTheory Set Real

/-- The two genuine outside intervals cost only their total unweighted mass. -/
theorem symmetric_doubling {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, 0 ≤ f t) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hout : ∀ t, R ≤ |t| → g t ≤ K*f t) :
    (∫ t in -(2*R)..2*R, g t) ≤ (∫ t in -R..R, g t)+K*(∫ t in -(2*R)..2*R, f t) := by
  have split (h : ℝ → ℝ) (hh : Continuous h) :
      (∫ t in -(2*R)..2*R, h t) =
      (∫ t in -(2*R)..-R, h t)+(∫ t in -R..R, h t)+(∫ t in R..2*R, h t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hh.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  have hl : (∫ t in -(2*R)..-R, g t) ≤ K*(∫ t in -(2*R)..-R, f t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _) ((hf.const_mul K).intervalIntegrable _ _)
    intro t ht
    exact hout t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
  have hr : (∫ t in R..2*R, g t) ≤ K*(∫ t in R..2*R, f t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (hg.intervalIntegrable _ _) ((hf.const_mul K).intervalIntegrable _ _)
    intro t ht
    exact hout t (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
  have hmid : 0 ≤ ∫ t in -R..R, f t := intervalIntegral.integral_nonneg_of_forall (by linarith) hf0
  rw [split g hg,split f hf]
  nlinarith

/-- The actual inverse-power weighted density is continuous. -/
theorem continuous_weighted {f : ℝ → ℝ} (hf : Continuous f) (α : ℝ) :
    Continuous (fun t => f t/(1+|t|)^α) := by
  apply hf.div
  · exact (continuous_const.add continuous_abs).rpow_const (fun t => Or.inl (ne_of_gt (show (0 : ℝ) < 1+|t| by positivity)))
  · intro t
    exact (Real.rpow_pos_of_pos (by positivity) α).ne'

/-- A polynomial cumulative moment gives its sharp truncated inverse-power weighted moment. -/
theorem exists_truncated_bound (d α : ℝ) (hα : 0 ≤ α) (hαd : α < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), Continuous f → (∀ t, 0 ≤ f t) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ T : ℝ, 1 ≤ T → (∫ t in -T..T, f t) ≤ A*T^d) →
      ∀ R : ℝ, 1 ≤ R → (∫ t in -R..R, f t/(1+|t|)^α) ≤ C*A*R^(d-α) := by
  let β := d-α
  have hβ : 0 < β := sub_pos.mpr hαd
  have hpow : 1 < (2 : ℝ)^β := Real.one_lt_rpow (by norm_num) hβ
  let K := 1+(2 : ℝ)^d/((2 : ℝ)^β-1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hK1 : 1 ≤ K := by
    dsimp [K]
    exact le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (by norm_num) _) (sub_pos.mpr hpow).le)
  have hKstep : K+(2 : ℝ)^d ≤ K*(2 : ℝ)^β := by
    have he : ((2 : ℝ)^β-1) ≠ 0 := ne_of_gt (sub_pos.mpr hpow)
    have heq : K*((2 : ℝ)^β-1) = ((2 : ℝ)^β-1)+(2 : ℝ)^d := by
      dsimp [K]
      field_simp
    nlinarith [heq]
  refine ⟨K*(2 : ℝ)^β,by positivity,?_⟩
  intro f hf hf0 A hA hb R hR
  let g := fun t => f t/(1+|t|)^α
  have hg : Continuous g := continuous_weighted hf α
  have hg0 : ∀ t, 0 ≤ g t := fun t => div_nonneg (hf0 t) (Real.rpow_nonneg (by positivity) _)
  have hbase : (∫ t in (-1 : ℝ)..1, g t) ≤ A := by
    have hp : (∫ t in (-1 : ℝ)..1, g t) ≤ ∫ t in (-1 : ℝ)..1, f t := by
      apply intervalIntegral.integral_mono_on (by norm_num) (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
      intro t _
      exact div_le_self (hf0 t) (Real.one_le_rpow (by linarith [abs_nonneg t]) hα)
    exact hp.trans (by simpa using hb 1 le_rfl)
  have hn (n : ℕ) : (∫ t in -((2 : ℝ)^n)..(2 : ℝ)^n, g t) ≤ K*A*((2 : ℝ)^n)^β := by
    induction n with
    | zero =>
      simp only [pow_zero,Real.one_rpow]
      exact hbase.trans (by nlinarith)
    | succ n ih =>
      let X : ℝ := (2 : ℝ)^n
      have hX : 0 < X := by dsimp [X]; positivity
      have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
      have hs := symmetric_doubling hf hg hf0 hX.le
        (show 0 ≤ X^(-α) from Real.rpow_nonneg hX.le _)
        (fun t ht => show g t ≤ X^(-α)*f t from by
          dsimp [g]
          rw [Real.rpow_neg hX.le,div_eq_mul_inv,mul_comm (X^α)⁻¹]
          apply mul_le_mul_of_nonneg_left _ (hf0 t)
          exact inv_anti₀ (Real.rpow_pos_of_pos hX α) (Real.rpow_le_rpow hX.le (by linarith) hα))
      have hm := hb (2*X) (by linarith)
      have he : X^(-α)*(2*X)^d = (2 : ℝ)^d*X^β := by
        rw [Real.mul_rpow (by norm_num) hX.le]
        rw [show X^(-α)*((2 : ℝ)^d*X^d) = (2 : ℝ)^d*(X^d*X^(-α)) by ring,
          ← Real.rpow_add hX]
        congr 2
      have hleft : (2 : ℝ)^(n+1) = 2*X := by dsimp [X]; rw [pow_succ]; ring
      rw [hleft,Real.mul_rpow (by norm_num) hX.le]
      calc
        _ ≤ (K*A*X^β)+X^(-α)*(A*(2*X)^d) := hs.trans (add_le_add ih (mul_le_mul_of_nonneg_left hm (by positivity)))
        _ = (K+(2 : ℝ)^d)*A*X^β := by rw [show X^(-α)*(A*(2*X)^d) = A*(X^(-α)*(2*X)^d) by ring,he]; ring
        _ ≤ (K*(2 : ℝ)^β)*A*X^β := by gcongr
        _ = _ := by ring
  obtain ⟨n,hnR,hRn⟩ := exists_nat_pow_near hR (by norm_num : (1 : ℝ) < 2)
  have hsub : (∫ t in -R..R, g t) ≤ ∫ t in -((2 : ℝ)^(n+1))..(2 : ℝ)^(n+1), g t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) (Filter.Eventually.of_forall hg0)
      (hg.intervalIntegrable _ _)
  calc
    _ ≤ K*A*((2 : ℝ)^(n+1))^β := hsub.trans (hn (n+1))
    _ ≤ K*A*(2*R)^β := by
      gcongr
      rw [pow_succ]
      linarith
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ R)]; ring

end DirichletWeylBound.DyadicMomentWeight
