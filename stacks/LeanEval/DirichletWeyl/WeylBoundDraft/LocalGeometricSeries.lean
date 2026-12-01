module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.LocalGeometricSeries

/-- Absolute local Ramanujan majorant: gcd(p^k,p^n) times the Dirichlet weight. -/
noncomputable def weight (p k : ℕ) (σ : ℝ) (n : ℕ) : ℝ :=
  (p : ℝ)^(min k n) * (p : ℝ)^(-(n : ℝ)*σ)

noncomputable def geometricConstant (δ : ℝ) : ℝ := (1-(2 : ℝ)^(-δ))⁻¹

theorem geometric_ratio_lt_one {δ : ℝ} (hδ : 0 < δ) : (2 : ℝ)^(-δ) < 1 := by
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem geometricConstant_pos {δ : ℝ} (hδ : 0 < δ) : 0 < geometricConstant δ :=
  inv_pos.mpr (sub_pos.mpr (geometric_ratio_lt_one hδ))

theorem weight_nonneg (p k : ℕ) (σ : ℝ) (n : ℕ) : 0 ≤ weight p k σ n := by
  unfold weight; positivity

theorem half_majorant {p : ℕ} (hp : 2 ≤ p) (k n : ℕ) {σ : ℝ} (hσ : 1/2 < σ) :
    weight p k σ n ≤ (p : ℝ)^((k : ℝ)/2) * ((2 : ℝ)^(-(σ-1/2)))^n := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  have hmin : (min k n : ℝ) ≤ (k : ℝ)/2+(n : ℝ)/2 := by
    have h : 2*min k n ≤ k+n := by omega
    have hh : (2 : ℝ)*(min k n : ℝ) ≤ (k : ℝ)+(n : ℝ) := by exact_mod_cast h
    linarith
  have he : weight p k σ n ≤ (p : ℝ)^((k : ℝ)/2) * ((p : ℝ)^(-(σ-1/2)))^n := by
    unfold weight
    rw [←Real.rpow_natCast,←Real.rpow_add hp0,←Real.rpow_mul_natCast hp0.le,
      ←Real.rpow_add hp0]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    push_cast
    nlinarith
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp) (by linarith)

theorem strong_majorant {p : ℕ} (hp : 2 ≤ p) (k n : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    weight p k σ n ≤ ((2 : ℝ)^(-(σ-1)))^n := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp1
  have he : weight p k σ n ≤ ((p : ℝ)^(-(σ-1)))^n := by
    unfold weight
    rw [←Real.rpow_natCast,←Real.rpow_add hp0,←Real.rpow_mul_natCast hp0.le]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    have h : (min k n : ℝ) ≤ n := by exact_mod_cast Nat.min_le_right k n
    push_cast
    nlinarith
  apply he.trans
  apply pow_le_pow_left₀ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp) (by linarith)

theorem summable_weight {p : ℕ} (hp : 2 ≤ p) (k : ℕ) {σ : ℝ} (hσ : 1/2 < σ) :
    Summable (weight p k σ) := by
  apply Summable.of_nonneg_of_le (weight_nonneg p k σ) (half_majorant hp k · hσ)
  exact (summable_geometric_of_lt_one (by positivity) (geometric_ratio_lt_one (by linarith : 0 < σ-1/2))).mul_left _

theorem half_sum_bound {p : ℕ} (hp : 2 ≤ p) (k : ℕ) {σ : ℝ} (hσ : 1/2 < σ) :
    (∑' n : ℕ, weight p k σ n) ≤ (p : ℝ)^((k : ℝ)/2)*geometricConstant (σ-1/2) := by
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ (2 : ℝ)^(-(σ-1/2)))
    (geometric_ratio_lt_one (by linarith : 0 < σ-1/2))
  calc
    _ ≤ ∑' n : ℕ, (p : ℝ)^((k : ℝ)/2)*((2 : ℝ)^(-(σ-1/2)))^n :=
      (summable_weight hp k hσ).tsum_le_tsum (half_majorant hp k · hσ) (hg.mul_left _)
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (geometric_ratio_lt_one (by linarith))]; rfl

theorem strong_sum_bound {p : ℕ} (hp : 2 ≤ p) (k : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, weight p k σ n) ≤ geometricConstant (σ-1) := by
  have hg := summable_geometric_of_lt_one (by positivity : 0 ≤ (2 : ℝ)^(-(σ-1)))
    (geometric_ratio_lt_one (by linarith : 0 < σ-1))
  calc
    _ ≤ ∑' n : ℕ, ((2 : ℝ)^(-(σ-1)))^n :=
      (summable_weight hp k (by linarith)).tsum_le_tsum (strong_majorant hp k · hσ) hg
    _ = _ := by rw [tsum_geometric_of_lt_one (by positivity) (geometric_ratio_lt_one (by linarith))]; rfl

end DirichletWeylBound.LocalGeometricSeries
