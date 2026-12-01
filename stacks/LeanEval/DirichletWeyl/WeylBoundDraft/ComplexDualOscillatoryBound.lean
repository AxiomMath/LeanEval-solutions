module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.DoubleDual

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.ComplexDualOscillatoryBound

/-- Every uniform scalar smooth-amplitude bound for a continuous multiplier transfers unchanged
to any complex Banach space, with genuine real derivative operator bounds. -/
theorem transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [IsScalarTower ℝ ℂ E]
    {k : ℝ→ℂ}(hk : Continuous k){S : Set ℝ}(hS : IsCompact S)(N : ℕ){C A : ℝ}
    (hC : 0≤C)(hA : 0≤A)
    (hscalar : ∀g : ℝ→ℂ,ContDiff ℝ ∞ g → Function.support g⊆S →
      ∀B : ℝ,0≤B → (∀n≤N,∀w∈S,‖iteratedDeriv n g w‖≤B) →
      ‖∫w : ℝ,g w*k w‖≤C*B)
    {a : ℝ→E}(ha : ContDiff ℝ ∞ a)(hs : Function.support a⊆S)
    (hj : ∀n≤N,∀w∈S,‖iteratedFDeriv ℝ n a w‖≤A) :
    ‖∫w : ℝ,k w • a w‖≤C*A := by
  have hc : HasCompactSupport a := HasCompactSupport.of_support_subset_isCompact hS hs
  have hi : Integrable (fun w=>k w • a w) :=
    (hk.smul ha.continuous).integrable_of_hasCompactSupport hc.smul_left
  apply NormedSpace.norm_le_dual_bound (𝕜:=ℂ) _ (mul_nonneg hC hA)
  intro f
  let g : ℝ→ℂ := fun w=>f (a w)
  have hg : ContDiff ℝ ∞ g := (f.restrictScalars ℝ).contDiff.comp ha
  have hgs : Function.support g⊆S := by
    intro w hw
    apply hs
    intro hzero
    exact hw (by simp [g,hzero])
  have hgj (n : ℕ)(hn : n≤N)(w : ℝ)(hw : w∈S) : ‖iteratedDeriv n g w‖≤A*‖f‖ := by
    rw [←norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hh := (f.restrictScalars ℝ).norm_iteratedFDeriv_comp_left (ha.contDiffAt (x:=w)) (n:=n) (by simp)
    change ‖iteratedFDeriv ℝ n g w‖≤_ at hh
    apply hh.trans
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact (mul_le_mul_of_nonneg_left (hj n hn w hw) (norm_nonneg f)).trans_eq (mul_comm _ _)
  have h := hscalar g hg hgs (A*‖f‖) (mul_nonneg hA (norm_nonneg f)) hgj
  have he : (∫w : ℝ,g w*k w)=f (∫w : ℝ,k w • a w) := by
    rw [←f.integral_comp_comm hi]
    congr 1
    funext w
    simp only [g,map_smul,smul_eq_mul,mul_comm]
  rw [he] at h
  exact h.trans_eq (mul_assoc _ _ _).symm

end DirichletWeylBound.ComplexDualOscillatoryBound
