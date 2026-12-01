module

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import LeanEval.DirichletWeyl.WeylBoundDraft.WeakInterval

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PrimitiveWeakInterval
open Set MeasureTheory
open scoped ContDiff

/-- Real weak fundamental theorem on a finite interval, with an arbitrary anchor in that interval. -/
theorem real_ibp {a b c : ℝ} (_hab : a < b) (hc : c ∈ uIcc a b)
    {g φ : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ x in a..b, (∫ t in c..x, g t) * deriv φ x) = -(∫ x in a..b, g x * φ x) := by
  have hF := hg.absolutelyContinuousOnInterval_intervalIntegral hc
  have h := hF.integral_mul_deriv_eq_deriv_mul (WeakInterval.contDiff_ac (hφ.of_le (by norm_cast)))
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl a) (hs h).1)
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl b) (hs h).2)
  rw [h, hφa, hφb, mul_zero, mul_zero, sub_self, zero_sub]
  congr 1
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hg.ae_hasDerivAt_integral] with x hx hxmem
  rw [(hx (uIoc_subset_uIcc hxmem) c hc).deriv]

/-- Complex weak fundamental theorem derived from its genuine real-coordinate identities. -/
theorem complex_ibp {a b c : ℝ} (hab : a < b) (hc : c ∈ uIcc a b)
    {g : ℝ → ℂ} {φ : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ Ioo a b) :
    (∫ x in a..b, deriv φ x • (∫ t in c..x, g t)) = -(∫ x in a..b, φ x • g x) := by
  have hP := intervalIntegral.continuousOn_primitive_interval' hg hc
  have hd : Continuous (deriv φ) := by
    have hh : ContDiff ℝ ∞ (deriv φ) := by simpa using hφ.deriv'
    exact hh.continuous
  have hiL : IntervalIntegrable (fun x => deriv φ x • (∫ t in c..x, g t)) volume a b :=
    (hd.continuousOn.smul hP).intervalIntegrable
  have hiR : IntervalIntegrable (fun x => φ x • g x) volume a b := by
    simpa only [Complex.real_smul, Function.comp_apply, Complex.ofRealCLM_apply] using hg.continuousOn_mul
      (Complex.ofRealCLM.continuous.comp hφ.continuous).continuousOn
  have hL (L : ℂ →L[ℝ] ℝ) :
      L (∫ x in a..b, deriv φ x • (∫ t in c..x, g t)) =
        -L (∫ x in a..b, φ x • g x) := by
    have hgL : IntervalIntegrable (fun x => L (g x)) volume a b :=
      ⟨L.integrable_comp hg.1,L.integrable_comp hg.2⟩
    rw [← L.intervalIntegral_comp_comm hiL, ← L.intervalIntegral_comp_comm hiR]
    calc
      _ = ∫ x in a..b, (∫ t in c..x, L (g t)) * deriv φ x := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [L.map_smul, ← L.intervalIntegral_comp_comm (hg.mono_set (uIcc_subset_uIcc hc hx))]
        exact mul_comm _ _
      _ = -(∫ x in a..b, L (g x) * φ x) := real_ibp hab hc hgL hφ hs
      _ = _ := by simp only [map_smul, smul_eq_mul, mul_comm]
  apply Complex.ext
  · simpa using hL Complex.reCLM
  · simpa using hL Complex.imCLM

end DirichletWeylBound.PrimitiveWeakInterval
