module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLogMellinPhase
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortStationaryVanDerCorput

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CoshLogMellinVanDerCorput

lemma negative_half_div {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (a/b^2)^(-1/2:ℝ)=b/Real.sqrt a := by
  have he : a/b^2=(Real.sqrt a/b)^2 := by rw [div_pow,Real.sq_sqrt ha.le]
  rw [he,← Real.rpow_natCast,← Real.rpow_mul (div_nonneg (Real.sqrt_nonneg a) hb.le)]
  norm_num [Real.rpow_neg_one]

lemma decay_factor {y R : ℝ} (hy : y≠0) (hR : 0<R) :
    (2*|y|/(Real.cosh 1^2*R^2))^(-1/2:ℝ) ≤ Real.cosh 1*R/Real.sqrt |y| := by
  have hy' : 0 < |y| := abs_pos.mpr hy
  rw [← mul_pow,negative_half_div (by positivity) (mul_pos (Real.cosh_pos 1) hR)]
  gcongr
  nlinarith [abs_nonneg y]

/-- Finite-interval stationary estimate for the genuine logarithmic residual phase.
The interval stays away from zero; its amplitude uses true full-line variation. -/
theorem interval_bound {a : ℝ → ℂ} {T y R M u v : ℝ}
    (hy : y≠0) (hR : 0<R) (hR1 : R≤1) (huv : u<v)
    (hsupport : ∀ w ∈ uIcc u v, w≠0 ∧ |w|≤R)
    (ha : ContDiff ℝ 1 a) (hi : Integrable (deriv a)) (hM : ∀ w, ‖a w‖≤M) :
    ‖∫ w in u..v, Complex.exp ((CoshLogMellinPhase.phase T y w:ℂ)*I)*a w‖ ≤
      8*(2*|y|/(Real.cosh 1^2*R^2))^(-1/2:ℝ)*(M+∫ w : ℝ, ‖deriv a w‖) := by
  have hsub : uIcc u v ⊆ ({0}ᶜ : Set ℝ) := by
    intro w hw
    exact (hsupport w hw).1
  have hφ : ContDiffOn ℝ 2 (CoshLogMellinPhase.phase T y) (uIcc u v) :=
    ((CoshLogMellinPhase.contDiffOn_phase T y).mono hsub).of_le (by simp)
  have hφat (w : ℝ) (hw : w∈uIcc u v) : ContDiffAt ℝ 2 (CoshLogMellinPhase.phase T y) w :=
    ((CoshLogMellinPhase.contDiffOn_phase T y).contDiffAt (isOpen_compl_singleton.mem_nhds (hsub hw))).of_le (by simp)
  have hL : 0<2*|y|/(Real.cosh 1^2*R^2) := by
    have hy' : 0 < |y| := abs_pos.mpr hy
    positivity
  have h := ContinuousVanDerCorput.norm_integral_exp_mul_I_le_of_order_ge_two (k:=2)
    (by norm_num) hφ ha.contDiffOn
    (fun w hw => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc huv.ne) (hφat w hw) hw,
        CoshLogMellinPhase.second_deriv T y (hsupport w hw).1]
      exact CoshLogMellinPhase.curvature_lower y hR hR1 (hsupport w hw).1 (hsupport w hw).2) hL
  simp only [smul_eq_mul] at h
  have hc : ContinuousVanDerCorput.VanDerCorput.c 2=(8:ℝ) := by norm_num [ContinuousVanDerCorput.VanDerCorput.c]
  rw [hc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (hM v)
    (ShortStationaryVanDerCorput.variation_on_interval ha hi huv)) (by positivity))

end DirichletWeylBound.CoshLogMellinVanDerCorput
