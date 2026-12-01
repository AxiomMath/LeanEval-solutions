module

import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Set
namespace DirichletWeylBound.ExponentialPhaseParameters

def size (P t : ℝ) : ℝ := 1+P+|t|
def gapConstant (a b : ℝ) : ℝ := (4/Real.exp a+2/Real.exp b+3)⁻¹

lemma size_pos {P t : ℝ} (hP : 1 ≤ P) : 0 < size P t := by
  unfold size
  linarith [abs_nonneg t]

lemma normalized_parameter {P t : ℝ} (hP : 1 ≤ P) : P/size P t ∈ Icc (0 : ℝ) 1 := by
  have hR := size_pos (t := t) hP
  constructor
  · exact div_nonneg (by linarith) hR.le
  · apply (div_le_one hR).mpr
    unfold size
    linarith [abs_nonneg t]

lemma gapConstant_pos (a b : ℝ) : 0 < gapConstant a b := by
  unfold gapConstant
  positivity

lemma raw_gap {a b u P t : ℝ} (hP : 1 ≤ P) (hu : u ∈ Icc a b)
    (ht : t ≤ P*Real.exp a/2 ∨ 2*P*Real.exp b ≤ t) :
    size P t ≤ (4/Real.exp a+2/Real.exp b+3)*|P*Real.exp u-t| := by
  have hP0 : 0 < P := by linarith
  have ha := Real.exp_pos a
  have hb := Real.exp_pos b
  have hu0 := Real.exp_pos u
  have hau := Real.exp_le_exp.mpr hu.1
  have hub := Real.exp_le_exp.mpr hu.2
  have hpa : P*Real.exp a ≤ P*Real.exp u := mul_le_mul_of_nonneg_left hau hP0.le
  have hpb : P*Real.exp u ≤ P*Real.exp b := mul_le_mul_of_nonneg_left hub hP0.le
  rcases ht with ht | ht
  · have hd : 0 < P*Real.exp u-t := by nlinarith [mul_pos hP0 ha]
    have hpd : P ≤ (2/Real.exp a)*(P*Real.exp u-t) := by
      have hh : P ≤ (2*(P*Real.exp u-t))/Real.exp a := (le_div_iff₀ ha).mpr (by nlinarith)
      exact hh.trans_eq (by ring)
    have htd : |t| ≤ P*Real.exp u-t := abs_le.mpr ⟨by nlinarith [mul_pos hP0 hu0],by linarith⟩
    rw [abs_of_pos hd]
    calc
      _ ≤ 2*P+|t| := by unfold size; linarith
      _ ≤ 2*((2/Real.exp a)*(P*Real.exp u-t))+(P*Real.exp u-t) := by linarith
      _ = (4/Real.exp a+1)*(P*Real.exp u-t) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hd.le
        linarith [div_pos (by norm_num : (0 : ℝ) < 2) hb]
  · have ht0 : 0 < t := by nlinarith [mul_pos hP0 hb]
    have hd : 0 < t-P*Real.exp u := by nlinarith [mul_pos hP0 hb]
    have hpd : P ≤ (t-P*Real.exp u)/Real.exp b := (le_div_iff₀ hb).mpr (by linarith)
    have htd : t ≤ 2*(t-P*Real.exp u) := by linarith
    rw [abs_of_neg (by linarith : P*Real.exp u-t < 0)]
    calc
      _ ≤ 2*P+t := by unfold size; rw [abs_of_pos ht0]; linarith
      _ ≤ 2*((t-P*Real.exp u)/Real.exp b)+2*(t-P*Real.exp u) := by linarith
      _ = (2/Real.exp b+2)*(-(P*Real.exp u-t)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith [div_pos (by norm_num : (0 : ℝ) < 4) ha]

lemma normalized_gap {a b u P t : ℝ} (hP : 1 ≤ P) (hu : u ∈ Icc a b)
    (ht : t ≤ P*Real.exp a/2 ∨ 2*P*Real.exp b ≤ t) :
    gapConstant a b ≤ |(P/size P t)*Real.exp u-t/size P t| := by
  have hR := size_pos (t := t) hP
  have hK : 0 < 4/Real.exp a+2/Real.exp b+3 := by positivity
  have hg := raw_gap hP hu ht
  rw [show (P/size P t)*Real.exp u-t/size P t = (P*Real.exp u-t)/size P t by ring,
    abs_div,abs_of_pos hR,gapConstant,← one_div]
  apply (div_le_div_iff₀ hK hR).mpr
  nlinarith

end DirichletWeylBound.ExponentialPhaseParameters
