module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set Filter
open scoped Topology ContDiff
namespace DirichletWeylBound.CoshTailCoefficients

@[expose]
def invSinh (v : ℝ) : ℂ := (Real.sinh v : ℂ)⁻¹
@[expose]
def coth (v : ℝ) : ℂ := (Real.cosh v : ℂ) / (Real.sinh v : ℂ)

lemma sinh_ne_zero {v : ℝ} (hv : 0 < v) : (Real.sinh v : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hv).ne'

lemma contDiffOn_invSinh : ContDiffOn ℝ ∞ invSinh (Ioi 0) := by
  unfold invSinh
  exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_sinh).contDiffOn.inv
    (fun v hv => sinh_ne_zero hv)

lemma contDiffOn_coth : ContDiffOn ℝ ∞ coth (Ioi 0) := by
  have h : ContDiffOn ℝ ∞ (fun v : ℝ => (Real.cosh v : ℂ)) (Ioi 0) :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_cosh).contDiffOn
  unfold coth
  simp only [div_eq_mul_inv]
  exact h.mul contDiffOn_invSinh

lemma hasDerivAt_invSinh {v : ℝ} (hv : 0 < v) :
    HasDerivAt invSinh (-invSinh v * coth v) v := by
  have hs := sinh_ne_zero hv
  refine (((Real.hasDerivAt_sinh v).ofReal_comp).inv hs).congr_deriv ?_
  unfold invSinh coth
  field_simp

lemma hasDerivAt_coth {v : ℝ} (hv : 0 < v) :
    HasDerivAt coth (-invSinh v * invSinh v) v := by
  have hs := sinh_ne_zero hv
  refine (((Real.hasDerivAt_cosh v).ofReal_comp).div
    ((Real.hasDerivAt_sinh v).ofReal_comp) hs).congr_deriv ?_
  unfold invSinh
  have hc : (Real.cosh v : ℂ)^2 - (Real.sinh v : ℂ)^2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq v
  have hn : (Real.sinh v : ℂ) * (Real.sinh v : ℂ) -
      (Real.cosh v : ℂ) * (Real.cosh v : ℂ) = -1 := by linear_combination -hc
  rw [hn]
  field_simp

lemma norm_iteratedDeriv_mul_le {f g : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    {v : ℝ} (hv : 0 < v) (n : ℕ) :
    ‖iteratedDeriv n (fun v => f v * g v) v‖ ≤ ∑ i ∈ Finset.range (n+1),
      (n.choose i : ℝ) * ‖iteratedDeriv i f v‖ * ‖iteratedDeriv (n-i) g v‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg (isOpen_Ioi.uniqueDiffOn) hv (n := n) (by simp)
  have he (i : ℕ) (f : ℝ → ℂ) : iteratedFDerivWithin ℝ i f (Ioi 0) v = iteratedFDeriv ℝ i f v :=
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := f) i isOpen_Ioi hv
  simp only [he, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  exact h

lemma iteratedDeriv_invSinh_succ (n : ℕ) {v : ℝ} (hv : 0 < v) :
    iteratedDeriv (n+1) invSinh v = -iteratedDeriv n (fun v => invSinh v * coth v) v := by
  rw [iteratedDeriv_succ']
  have he : Set.EqOn (deriv invSinh) (fun v => -(invSinh v * coth v)) (Ioi 0) := by
    intro u hu
    rw [(hasDerivAt_invSinh hu).deriv]
    ring
  rw [he.iteratedDeriv_of_isOpen isOpen_Ioi n hv, iteratedDeriv_fun_neg]

lemma iteratedDeriv_coth_succ (n : ℕ) {v : ℝ} (hv : 0 < v) :
    iteratedDeriv (n+1) coth v = -iteratedDeriv n (fun v => invSinh v * invSinh v) v := by
  rw [iteratedDeriv_succ']
  have he : Set.EqOn (deriv coth) (fun v => -(invSinh v * invSinh v)) (Ioi 0) := by
    intro u hu
    rw [(hasDerivAt_coth hu).deriv]
    ring
  rw [he.iteratedDeriv_of_isOpen isOpen_Ioi n hv, iteratedDeriv_fun_neg]

lemma base_bound {v : ℝ} (hv : (1/2 : ℝ) ≤ v) :
    ‖invSinh v‖ ≤ 1 + (Real.sinh (1/2))⁻¹ ∧
    ‖coth v‖ ≤ 1 + (Real.sinh (1/2))⁻¹ := by
  have hs : 0 < Real.sinh v := Real.sinh_pos_iff.mpr (by linarith)
  have ha : 0 < Real.sinh (1/2 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  have hle : Real.sinh (1/2 : ℝ) ≤ Real.sinh v := Real.sinh_le_sinh.mpr hv
  have hi : (Real.sinh v)⁻¹ ≤ (Real.sinh (1/2))⁻¹ := inv_anti₀ ha hle
  have hc : Real.cosh v ≤ 1 + Real.sinh v := by nlinarith [Real.cosh_sq v, Real.cosh_pos v]
  simp only [invSinh, coth, norm_inv, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs, abs_of_pos (Real.cosh_pos v)]
  constructor
  · linarith
  · calc
      _ ≤ (1 + Real.sinh v) / Real.sinh v := div_le_div_of_nonneg_right hc hs.le
      _ = 1 + (Real.sinh v)⁻¹ := by field_simp; ring
      _ ≤ _ := by linarith

lemma exists_hyperbolic_deriv_bound (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ i ≤ n, ∀ v : ℝ, (1/2 : ℝ) ≤ v →
      ‖iteratedDeriv i invSinh v‖ ≤ C ∧ ‖iteratedDeriv i coth v‖ ≤ C := by
  induction n with
  | zero =>
    refine ⟨1+(Real.sinh (1/2))⁻¹, by positivity, fun i hi v hv => ?_⟩
    have : i = 0 := by omega
    subst i
    exact base_bound hv
  | succ n ih =>
    obtain ⟨C,hC,hb⟩ := ih
    let D : ℝ := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)*C*C
    have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => by positivity)
    refine ⟨C+D+1, by positivity, fun i hi v hv => ?_⟩
    by_cases hin : i ≤ n
    · exact ⟨(hb i hin v hv).1.trans (by linarith), (hb i hin v hv).2.trans (by linarith)⟩
    have hie : i = n+1 := by omega
    subst i
    have hv0 : 0 < v := by linarith
    rw [iteratedDeriv_invSinh_succ n hv0, iteratedDeriv_coth_succ n hv0, norm_neg, norm_neg]
    have hprod (g : ℝ → ℂ) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
        (hgb : ∀ i ≤ n, ‖iteratedDeriv i g v‖ ≤ C) :
        ‖iteratedDeriv n (fun u => invSinh u * g u) v‖ ≤ D := by
      apply (norm_iteratedDeriv_mul_le contDiffOn_invSinh hg hv0 n).trans
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb i hi' v hv).1 (by positivity))
        (hgb (n-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    exact ⟨(hprod coth contDiffOn_coth (fun i hi => (hb i hi v hv).2)).trans (by linarith),
      (hprod invSinh contDiffOn_invSinh (fun i hi => (hb i hi v hv).1)).trans (by linarith)⟩

end DirichletWeylBound.CoshTailCoefficients
