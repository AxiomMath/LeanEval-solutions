module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortExponentialMultiplier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.PositiveIntervalCutoff

/-- A fixed smooth scalar cutoff equal to one on the prescribed positive interval. -/
def cutoff (a b x : ℝ) : ℂ :=
  ((Real.smoothTransition (2*x/a-1)*Real.smoothTransition (2-x/b):ℝ):ℂ)

lemma contDiff (a b : ℝ) : ContDiff ℝ ∞ (cutoff a b) := by
  apply Complex.ofRealCLM.contDiff.comp
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma eq_one {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : x∈Icc a b) : cutoff a b x=1 := by
  have hl : 1≤2*x/a-1 := by rw [le_sub_iff_add_le,le_div_iff₀ ha];linarith [hx.1]
  have hu : 1≤2-x/b := by rw [le_sub_iff_add_le];have h := (div_le_one hb).mpr hx.2;linarith
  simp [cutoff,Real.smoothTransition.one_of_one_le hl,Real.smoothTransition.one_of_one_le hu]

lemma norm_le_one (a b x : ℝ) : ‖cutoff a b x‖≤1 := by
  rw [cutoff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (by norm_num)

lemma support {a b : ℝ} (ha : 0<a) (hb : 0<b) : Function.support (cutoff a b) ⊆ Icc (a/2) (2*b) := by
  intro x hx
  constructor
  · by_contra h
    have hz : 2*x/a-1≤0 := by rw [sub_nonpos,div_le_one ha];linarith
    exact hx (by simp [cutoff,Real.smoothTransition.zero_of_nonpos hz])
  · by_contra h
    have hz : 2-x/b≤0 := by rw [sub_nonpos,le_div_iff₀ hb];linarith
    exact hx (by simp [cutoff,Real.smoothTransition.zero_of_nonpos hz])

lemma compact {a b : ℝ} (ha : 0<a) (hb : 0<b) : HasCompactSupport (cutoff a b) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support ha hb)

lemma phase_eq {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : x∈Icc a b) (P : ℝ) :
    CubicPhaseMellin.phaseProfile (cutoff a b) P x=Complex.exp ((P*x:ℝ)*I) := by
  simp [CubicPhaseMellin.phaseProfile,eq_one ha hb hx,mul_comm]

end DirichletWeylBound.PositiveIntervalCutoff
