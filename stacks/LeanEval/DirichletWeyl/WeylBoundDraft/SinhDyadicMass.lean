module
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

set_option maxSynthPendingDepth 3

@[expose] public noncomputable section
namespace DirichletWeylBound.SinhDyadicMass
open Real

def radius (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)
lemma radius_zero : radius 0 = 1/2 := by unfold radius; norm_num
lemma radius_pos (n : ℕ) : 0<radius n := by unfold radius;positivity
lemma radius_le_half (n : ℕ) : radius n≤1/2 := by
  unfold radius
  rw [pow_succ]
  exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
lemma radius_succ (n : ℕ) : radius (n+1)=radius n/2 := by unfold radius;rw [pow_succ];ring

/-- A scalar telescoping difference controls the true normalized shell weight. -/
lemma gain {a : ℝ}(ha : 0≤a) : a/(1+a/2)^2≤4*(1/(1+a/2)-1/(1+a)) := by
  have h1 : 0<1+a/2 := by positivity
  have h2 : 0<1+a := by positivity
  have he : 4*(1/(1+a/2)-1/(1+a))=(2*a)/((1+a/2)*(1+a)) := by field_simp;ring
  rw [he]
  apply (div_le_div_iff₀ (sq_pos_of_pos h1) (mul_pos h1 h2)).mpr
  nlinarith only [ha,sq_nonneg a]

/-- Every finite inward shell sum is uniformly bounded, including the transition Delta*r=1. -/
lemma sum {Δ : ℝ}(hΔ : 0≤Δ)(N : ℕ) :
    (∑n∈Finset.range N,Δ*radius n/(1+Δ*radius n/2)^2)≤4 := by
  let f := fun n : ℕ=>1/(1+Δ*radius n)
  have hf (n : ℕ) : 0≤f n ∧ f n≤1 := by
    dsimp [f]
    have hh := mul_nonneg hΔ (radius_pos n).le
    constructor
    · exact div_nonneg zero_le_one (by linarith only [hh])
    · exact (div_le_one (by linarith only [hh] : 0<1+Δ*radius n)).mpr (by linarith only [hh])
  calc
    _ ≤ ∑n∈Finset.range N,4*(f (n+1)-f n) := by
      apply Finset.sum_le_sum
      intro n _
      simpa only [f,radius_succ,mul_div_assoc] using gain (mul_nonneg hΔ (radius_pos n).le)
    _ = 4*(f N-f 0) := by rw [←Finset.mul_sum,Finset.sum_range_sub]
    _ ≤ 4 := by linarith only [(hf N).2,(hf 0).1]

/-- A finite inward depth suffices for any positive original height and cutoff radius. -/
lemma exists_depth {X R : ℝ}(hX : 0<X)(hR : 0<R) : ∃N : ℕ,2*X*radius N≤R := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos hR hX) (by norm_num : (1/2:ℝ)<1)
  refine ⟨N,?_⟩
  have h := (lt_div_iff₀ hX).mp hN
  unfold radius
  rw [pow_succ]
  nlinarith only [h]

end DirichletWeylBound.SinhDyadicMass
