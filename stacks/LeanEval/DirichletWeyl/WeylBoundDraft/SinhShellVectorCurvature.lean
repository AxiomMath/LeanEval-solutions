module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellVectorNonstationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.VectorCoshLogMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
open scoped ContDiff Topology
namespace DirichletWeylBound.SinhShellVectorCurvature
open SinhShellSignedPhase

/-- The actual second derivative after the shell rescaling; the linear carrier disappears. -/
lemma second_deriv {r w : ℝ}(hr : 0<r)(hw : 1/4<w)(b y : ℝ) :
    iteratedDeriv 2 (phase b y r) w=r^2*CoshLogMellinPhase.curvature (-y) (r*w) := by
  have he : deriv (phase b y r)=ᶠ[𝓝 w] fun t=>r*CoshLogMellinPhase.slope (-b) (-y) (r*t) := by
    filter_upwards [eventually_gt_nhds hw] with t ht
    have ht0 : 0<t := by linarith only [ht]
    rw [SinhShellSignedPhase.derivative ht,SinhShellMellinPhase.kernel,
      SinhShellMellinPhase.scale_eq ht.le,SinhCompactification.scaled_eq hr.ne',CoshLogMellinPhase.slope]
    field_simp
    ring
  have hd := ((CoshLogMellinPhase.hasDerivAt_slope (-b) (-y)
    (mul_pos hr (by linarith only [hw] : 0<w)).ne').comp w ((hasDerivAt_id w).const_mul r)).const_mul r
  simp only [Function.comp_apply,mul_one] at hd
  rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq,hd.deriv]
  ring

/-- The rescaled curvature is uniformly comparable to |y| on the fixed shell. -/
lemma curvature_lower {r w : ℝ}(hr : 0<r)(hr1 : r≤1/2)(hw : w∈Icc (1/2:ℝ) 2)(b y : ℝ) :
    2*|y|/(Real.cosh 1^2*2^2)≤|iteratedDeriv 2 (phase b y r) w| := by
  have hw0 : 0<w := by linarith only [hw.1]
  have hh := CoshLogMellinPhase.curvature_lower (-y) (by positivity : 0<2*r)
    (by linarith only [hr1] : 2*r≤1) (mul_pos hr hw0).ne'
    (by rw [abs_of_pos (mul_pos hr hw0)];nlinarith only [hw.2,hr] : |r*w|≤2*r)
  rw [second_deriv hr (by linarith only [hw.1] : 1/4<w),abs_mul,abs_of_nonneg (sq_nonneg r)]
  have he : 2*|y|/(Real.cosh 1^2*2^2)=r^2*(2*|-y|/(Real.cosh 1^2*(2*r)^2)) := by
    rw [abs_neg]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg r)

/-- Vector curvature on the actual fixed shell, using genuine amplitude variation. -/
theorem bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [IsScalarTower ℝ ℂ E] {a : ℝ→E}{b y r M V : ℝ}
    (hr : 0<r)(hr1 : r≤1/2)(hy : y≠0)
    (ha : ContDiff ℝ 1 a)(hs : Function.support a⊆Icc (1/2:ℝ) 2)
    (hi : Integrable (deriv a))(_hM : 0≤M)(hb : ∀w,‖a w‖≤M)
    (_hV : 0≤V)(hv : (∫w : ℝ,‖deriv a w‖)≤V) :
    ‖∫w : ℝ,Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I) • a w‖≤
      16*Real.cosh 1*(M+V)/Real.sqrt |y| := by
  have huv : (1/2:ℝ)<2 := by norm_num
  have hφ : ContDiff ℝ 2 (phase b y r) := (SinhShellSignedPhase.smooth b y r).of_le (by simp)
  have hL : 0<2*|y|/(Real.cosh 1^2*2^2) := by have hh := abs_pos.mpr hy;positivity
  have hh := ContinuousVanDerCorput.norm_integral_exp_mul_I_le_of_order_ge_two (k:=2)
    (by norm_num) hφ.contDiffOn ha.contDiffOn
    (fun w hw=>by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc huv.ne) (hφ.contDiffAt) hw]
      exact curvature_lower hr hr1 (by simpa only [uIcc_of_le huv.le] using hw) b y) hL
  have hc : ContinuousVanDerCorput.VanDerCorput.c 2=(8:ℝ) := by
    norm_num [ContinuousVanDerCorput.VanDerCorput.c]
  rw [hc] at hh
  have he : (∫w in (1/2:ℝ)..2,Complex.exp ((phase b y r w:ℂ)*I) • a w)=
      ∫w : ℝ,Complex.exp ((phase b y r w:ℂ)*I) • a w := by
    rw [intervalIntegral.integral_of_le huv.le,←integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    have hz : a w=0 := by by_contra hn;exact hw (hs hn)
    simp only [hz,smul_zero]
  rw [he,←SinhShellVectorNonstationary.norm_original hs hr b y] at hh
  apply hh.trans
  calc
    _ ≤ 8*(Real.cosh 1*2/Real.sqrt |y|)*(M+V) := by
      gcongr
      · exact CoshLogMellinVanDerCorput.decay_factor hy (by norm_num : (0:ℝ)<2)
      · exact hb 2
      · exact (VectorCoshLogMellin.variation_on_interval ha hi huv).trans hv
    _ = _ := by ring

/-- Compact support turns the zeroth and first genuine shell jets into the full curvature gain. -/
theorem bound_of_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [IsScalarTower ℝ ℂ E] {a : ℝ→E}{b y r A : ℝ}
    (hr : 0<r)(hr1 : r≤1/2)(hy : y≠0)(hA : 0≤A)
    (ha : ContDiff ℝ ∞ a)(hs : Function.support a⊆Icc (1/2:ℝ) 2)
    (hj : ∀n≤1,∀w∈Icc (1/2:ℝ) 2,‖iteratedFDeriv ℝ n a w‖≤A) :
    ‖∫w : ℝ,Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I) • a w‖≤
      48*Real.cosh 1*A/Real.sqrt |y| := by
  have hc : HasCompactSupport a := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hi : Integrable (deriv a) :=
    (ha.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc.deriv
  have hds : Function.support (deriv a)⊆Icc (1/2:ℝ) 2 :=
    support_deriv_subset.trans (closure_minimal hs isClosed_Icc)
  have hb (w : ℝ) : ‖a w‖≤A := by
    by_cases hw : w∈Icc (1/2:ℝ) 2
    · simpa only [norm_iteratedFDeriv_zero] using hj 0 (by norm_num) w hw
    · have hz : a w=0 := by by_contra hn;exact hw (hs hn)
      simpa only [hz,norm_zero] using hA
  have hd (w : ℝ) : ‖deriv a w‖≤A := by
    by_cases hw : w∈Icc (1/2:ℝ) 2
    · simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_one] using hj 1 le_rfl w hw
    · have hz : deriv a w=0 := by by_contra hn;exact hw (hds hn)
      simpa only [hz,norm_zero] using hA
  have he : (∫w in (1/2:ℝ)..2,‖deriv a w‖)=∫w : ℝ,‖deriv a w‖ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ)≤2),←integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    have hz : deriv a w=0 := by by_contra hn;exact hw (hds hn)
    simp only [hz,norm_zero]
  have hv : (∫w : ℝ,‖deriv a w‖)≤2*A := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun w=>‖deriv a w‖) (a:=(1/2:ℝ)) (b:=2) (C:=A) (fun w _=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hd w)
    rw [he,Real.norm_of_nonneg (integral_nonneg (fun w=>norm_nonneg _))] at hh
    norm_num at hh
    nlinarith only [hh,hA]
  have hh := bound (b:=b) hr hr1 hy (ha.of_le (by simp : (1:ℕ∞ω)≤∞)) hs hi hA hb (by positivity : 0≤2*A) hv
  exact hh.trans_eq (by ring)

end DirichletWeylBound.SinhShellVectorCurvature
