module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicPartition
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScaledCutoffVariation
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellCutoff

def window (w : ℝ) : ℂ := (DyadicPartition.window w:ℂ)

lemma smooth_window : ContDiff ℝ ∞ window := Complex.ofRealCLM.contDiff.comp DyadicPartition.contDiff_window

lemma norm_window (w : ℝ) : ‖window w‖≤1 := by
  rw [window,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (DyadicPartition.window_nonneg w)]
  exact DyadicPartition.window_le_one w

lemma support_window : Function.support window⊆Icc (1/2:ℝ) 2 := by
  intro w hw
  exact DyadicPartition.support_window (by simpa only [Function.mem_support,window,ne_eq,Complex.ofReal_eq_zero] using hw)

lemma compact_window : HasCompactSupport window :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_window

/-- The original nearzero complement times the true positive dyadic shell. S is R/(X*r). -/
def cutoff (S w : ℝ) : ℂ := window w*(1-ShortSmallCutoff.cutoff (w/S))

lemma smooth (S : ℝ) : ContDiff ℝ ∞ (cutoff S) :=
  smooth_window.mul (contDiff_const.sub (ShortSmallCutoff.smooth.comp (contDiff_id.div_const S)))

lemma support (S : ℝ) : tsupport (cutoff S)⊆Icc (1/2:ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro w hw
  exact support_window (by intro hz;apply hw;simp only [cutoff,hz,zero_mul])

lemma compact (S : ℝ) : HasCompactSupport (cutoff S) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (support S)

lemma norm_cutoff (S w : ℝ) : ‖cutoff S w‖≤1 := by
  rw [cutoff,norm_mul]
  exact (mul_le_mul (norm_window w) (ShortSmallCutoff.norm_complement_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- True total variation is uniform over every positive nearzero-to-shell scale ratio. -/
lemma exists_variation : ∃V : ℝ,0<V ∧ ∀S : ℝ,0<S →
    Integrable (deriv (cutoff S)) ∧ (∫w : ℝ,‖deriv (cutoff S) w‖)≤V := by
  have hiw : Integrable (deriv window) :=
    (smooth_window.continuous_deriv (by simp)).integrable_of_hasCompactSupport compact_window.deriv
  have hic : Integrable (deriv ShortSmallCutoff.cutoff) :=
    (ShortSmallCutoff.smooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport ShortSmallCutoff.compact.deriv
  refine ⟨(∫w : ℝ,‖deriv window w‖)+(∫w : ℝ,‖deriv ShortSmallCutoff.cutoff w‖)+1,by positivity,?_⟩
  intro S hS
  obtain ⟨hc,hi,hv⟩ := ScaledCutoffVariation.rescale (ShortSmallCutoff.smooth.of_le (by simp)) hS hic
  have hκ := smooth S
  have hiκ : Integrable (deriv (cutoff S)) :=
    (hκ.continuous_deriv (by simp)).integrable_of_hasCompactSupport (compact S).deriv
  have hp (w : ℝ) : ‖deriv (cutoff S) w‖≤‖deriv window w‖+‖deriv (fun t=>ShortSmallCutoff.cutoff (t/S)) w‖ := by
    have hw := (smooth_window.differentiable (by simp) w).hasDerivAt
    have hh := ((hasDerivAt_const w (1:ℂ)).sub (hc.differentiable (by norm_num) w).hasDerivAt)
    have he := (hw.mul hh).deriv
    change deriv (cutoff S) w=_ at he
    rw [he]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,zero_sub,norm_neg]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (ShortSmallCutoff.norm_complement_le_one _))
      (mul_le_of_le_one_left (norm_nonneg _) (norm_window w))
  refine ⟨hiκ,?_⟩
  have h := integral_mono hiκ.norm (hiw.norm.add hi.norm) hp
  simp only [Pi.add_apply] at h
  rw [integral_add hiw.norm hi.norm,hv] at h
  linarith

/-- A shell lying entirely inside the retained nearzero neighborhood contributes exactly zero here. -/
lemma eq_zero {S : ℝ}(hS : 2≤S) : cutoff S=0 := by
  funext w
  by_cases hw : window w=0
  · simp only [cutoff,hw,zero_mul,Pi.zero_apply]
  · have h := support_window hw
    have hS0 : 0<S := by linarith
    have hh : |w/S|≤1 := by
      rw [abs_div,abs_of_nonneg (by linarith [h.1]),abs_of_pos hS0]
      exact (div_le_one hS0).mpr (h.2.trans hS)
    simp only [cutoff,ShortSmallCutoff.one hh,sub_self,mul_zero,Pi.zero_apply]

end DirichletWeylBound.SinhShellCutoff
