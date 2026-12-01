module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothL2Tests
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallCutoff

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ExponentialTestMoment
open Complex Real MeasureTheory Set CompactSmoothL2Tests
open scoped ContDiff

/-- Exponential moment on the genuine compact smooth logarithmic test space. -/
def moment (g : space) : ℂ := ∫r:ℝ,(Real.exp (-r/2):ℂ)*g.val r

/-- Translated fixed nonnegative bump; its L2 norm is independent of the translation. -/
def test (a : ℝ) : space :=
  ⟨fun r => ShortSmallCutoff.cutoff (r+a),
    ShortSmallCutoff.smooth.comp (contDiff_id.add contDiff_const),
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Icc (-2-a) (2-a))) (by
      intro r hr
      have h := ShortSmallCutoff.support_subset hr
      exact (show r ∈ Icc (-2-a) (2-a) from ⟨by linarith [h.1],by linarith [h.2]⟩))⟩

lemma norm_test (a : ℝ) : ‖toLp (test a)‖=‖toLp (test 0)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [toLp_eq_schwartz,toLp_eq_schwartz,CompactFourierPairing.norm_toLp_sq,
    CompactFourierPairing.norm_toLp_sq]
  simp only [test,add_zero]
  exact integral_add_right_eq_self (μ:=volume) (fun r:ℝ => ‖ShortSmallCutoff.cutoff r‖^2) a

lemma moment_test (a : ℝ) : moment (test a)=(Real.exp (a/2):ℂ)*moment (test 0) := by
  have H : moment (test a)=∫r:ℝ,(Real.exp (-(r-a)/2):ℂ)*ShortSmallCutoff.cutoff r := by
    simpa only [moment,test,add_sub_cancel_right] using
      integral_add_right_eq_self (μ:=volume)
        (fun r:ℝ => (Real.exp (-(r-a)/2):ℂ)*ShortSmallCutoff.cutoff r) a
  rw [H]
  have he (r:ℝ) : (Real.exp (-(r-a)/2):ℂ)*ShortSmallCutoff.cutoff r=
      (Real.exp (a/2):ℂ)*((Real.exp (-r/2):ℂ)*ShortSmallCutoff.cutoff r) := by
    rw [show -(r-a)/2=a/2+(-r/2) by ring,Real.exp_add,Complex.ofReal_mul]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  simp only [moment,test,add_zero]

lemma moment_test_ne_zero : moment (test 0)≠0 := by
  have hp : 0<∫r:ℝ,Real.exp (-r/2)*ShortSmallCutoff.bump r := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((by fun_prop : Continuous (fun r:ℝ => Real.exp (-r/2))).mul ShortSmallCutoff.bump.continuous) (ShortSmallCutoff.bump.hasCompactSupport.mul_left)
      (fun r => mul_nonneg (Real.exp_pos _).le ShortSmallCutoff.bump.nonneg) (x:=0)
    have h0 : ShortSmallCutoff.bump 0=1 := ShortSmallCutoff.bump.one_of_mem_closedBall
      (by simp [ShortSmallCutoff.bump])
    simp [h0]
  have he : moment (test 0)=((∫r:ℝ,Real.exp (-r/2)*ShortSmallCutoff.bump r):ℝ) := by
    simp only [moment,test,add_zero,ShortSmallCutoff.cutoff,←Complex.ofReal_mul,integral_complex_ofReal]
  rw [he]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

/-- A multiple of the exponential moment is L2-bounded on genuine tests only when it is zero. -/
lemma zero_of_bound (c : ℂ) (C : ℝ)
    (h : ∀g:space,‖c*moment g‖≤C*‖toLp g‖) : c=0 := by
  by_contra hc
  have hc' : 0<‖c‖ := norm_pos_iff.mpr hc
  have hm : 0<‖moment (test 0)‖ := norm_pos_iff.mpr moment_test_ne_zero
  let d : ℝ := ‖c‖*‖moment (test 0)‖
  have hd : 0<d := mul_pos hc' hm
  let r : ℝ := C*‖toLp (test 0)‖/d
  have hb := h (test (2*r))
  rw [moment_test,norm_test,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,show 2*r/2=r by ring] at hb
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp r) hd.le
  have hr : r*d=C*‖toLp (test 0)‖ := div_mul_cancel₀ _ hd.ne'
  change r*d=C*‖toLp (test 0)‖ at hr
  dsimp only [d] at he
  nlinarith

end DirichletWeylBound.ExponentialTestMoment
