module
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.NaturalKernelScalar

/-- Geometric interpolation preserves one copy of each independent decay weight. -/
lemma interpolate {u D E C₁ C₂ : ℝ} (hu : 0 ≤ u) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (h₁ : u*D^2 ≤ C₁) (h₂ : u ≤ C₂*E^2) :
    u*D ≤ (C₁+C₂)*E := by
  have hp := mul_le_mul h₁ h₂ hu hC₁
  have hc : C₁*C₂ ≤ (C₁+C₂)^2 := by nlinarith
  have hs : (u*D)^2 ≤ ((C₁+C₂)*E)^2 := by
    have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg E)
    nlinarith
  exact (sq_le_sq₀ (mul_nonneg hu hD) (by positivity)).mp hs

/-- The literal outer tail beyond a positive real cutoff. -/
@[expose] def tail {E : Type*} [Zero E] (R : ℝ) (f : ℕ → E) (d : ℕ) : E :=
  if R < (d : ℝ) then f d else 0

lemma summable_norm_of_cube {E : Type*} [NormedAddCommGroup E] {H : ℝ} (hH : 0≤H)
    (f : ℕ → E) (hf : ∀ d : ℕ, ‖f d‖ ≤ H/(d : ℝ)^3) : Summable (fun d => ‖f d‖) := by
  have hs : Summable (fun d : ℕ => 1/(d : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  apply (hs.mul_left H).of_nonneg_of_le (fun d => norm_nonneg _)
  intro d
  by_cases hd : d=0
  · subst d
    simpa using hf 0
  have hd1 : (1 : ℝ)≤d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have hd0 : (0 : ℝ)<d := by linarith
  calc
    _ ≤ H/(d : ℝ)^3 := hf d
    _ ≤ H/(d : ℝ)^2 := div_le_div_of_nonneg_left hH (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hd1 (sq_nonneg (d:ℝ))])
    _ = _ := by ring

/-- An honest absolutely summable cubic tail, with no hidden dependence on its cutoff. -/
lemma sum_norm_tail_le {E : Type*} [NormedAddCommGroup E] {H R : ℝ} (hH : 0≤H) (hR : 0<R)
    (f : ℕ → E) (hf : ∀ d : ℕ, ‖f d‖ ≤ H/(d : ℝ)^3) :
    Summable (fun d => ‖tail R f d‖) ∧
      (∑' d : ℕ, ‖tail R f d‖) ≤ (H/R)*(∑' d : ℕ, 1/(d : ℝ)^2) := by
  have hs : Summable (fun d : ℕ => 1/(d : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have ht : ∀d : ℕ, ‖tail R f d‖ ≤ H/(d : ℝ)^3 := by
    intro d
    unfold tail
    split_ifs
    · exact hf d
    · simp only [norm_zero];positivity
  have hsum := summable_norm_of_cube hH (tail R f) ht
  refine ⟨hsum,?_⟩
  calc
    _ ≤ ∑' d : ℕ, (H/R)*(1/(d : ℝ)^2) := hsum.tsum_le_tsum (fun d => ?_) (hs.mul_left (H/R))
    _ = _ := hs.tsum_mul_left _
  unfold tail
  split_ifs with hd
  · have hd0 : (0 : ℝ)<d := hR.trans hd
    calc
      _ ≤ H/(d : ℝ)^3 := hf d
      _ ≤ H/(R*(d : ℝ)^2) := div_le_div_of_nonneg_left hH (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hd.le (sq_nonneg (d:ℝ))])
      _ = _ := by ring
  · simp only [norm_zero];positivity

end DirichletWeylBound.NaturalKernelScalar
