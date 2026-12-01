module

public import LeanEval.DirichletWeyl.WeylBoundDraft.VectorCoshLogMellin
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLogMellinFixedCap

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory Filter
namespace DirichletWeylBound.VectorCoshLogMellinCap
variable {E : Type*} [NormedAddCommGroup E]

variable [NormedSpace ℂ E] [CompleteSpace E] [IsScalarTower ℝ ℂ E]

/-- The genuine logarithmic residual-phase van der Corput bound works directly for
operator-valued transverse jets. -/
theorem interval_bound {a : ℝ → E} {T y R W M u v : ℝ}
    (hy : y≠0) (hR : 0<R) (hRW : R≤W) (huv : u<v)
    (hsupport : ∀w∈uIcc u v,w≠0 ∧ |w|≤R)
    (ha : ContDiff ℝ 1 a) (hi : Integrable (deriv a)) (hM : ∀w,‖a w‖≤M) :
    ‖∫w in u..v,Complex.exp ((CoshLogMellinPhase.phase T y w:ℂ)*I) • a w‖≤
      8*(2*|y|/(Real.cosh W^2*R^2))^(-1/2:ℝ)*(M+∫w : ℝ,‖deriv a w‖) := by
  have hsub : uIcc u v⊆({0}ᶜ : Set ℝ) := fun w hw => (hsupport w hw).1
  have hφ : ContDiffOn ℝ 2 (CoshLogMellinPhase.phase T y) (uIcc u v) :=
    ((CoshLogMellinPhase.contDiffOn_phase T y).mono hsub).of_le (by simp)
  have hφat (w : ℝ) (hw : w∈uIcc u v) : ContDiffAt ℝ 2 (CoshLogMellinPhase.phase T y) w :=
    ((CoshLogMellinPhase.contDiffOn_phase T y).contDiffAt
      (isOpen_compl_singleton.mem_nhds (hsub hw))).of_le (by simp)
  have hL : 0<2*|y|/(Real.cosh W^2*R^2) := by
    have hy' : 0 < |y| := abs_pos.mpr hy
    positivity
  have h := ContinuousVanDerCorput.norm_integral_exp_mul_I_le_of_order_ge_two (k := 2)
    (by norm_num) hφ ha.contDiffOn
    (fun w hw => by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc huv.ne) (hφat w hw) hw,
        CoshLogMellinPhase.second_deriv T y (hsupport w hw).1]
      exact CoshLogMellinFixedCap.curvature_lower y hR hRW (hsupport w hw).1 (hsupport w hw).2) hL
  have hc : ContinuousVanDerCorput.VanDerCorput.c 2=(8:ℝ) := by
    norm_num [ContinuousVanDerCorput.VanDerCorput.c]
  rw [hc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (hM v)
    (VectorCoshLogMellin.variation_on_interval ha hi huv)) (by positivity))

/-- Supremum plus full variation gives the exact square-root spectral gain for genuine
operator-valued amplitudes, uniformly in the carrier frequency T. -/
theorem sqrt_bound {a : ℝ → E} {T y R W M V u v : ℝ}
    (hy : y≠0) (hR : 0<R) (hRW : R≤W) (huv : u<v)
    (hsupport : ∀w∈uIcc u v,w≠0 ∧ |w|≤R)
    (ha : ContDiff ℝ 1 a) (hi : Integrable (deriv a))
    (hM : 0≤M) (hb : ∀w,‖a w‖≤M) (_hV : 0≤V) (hv : (∫w : ℝ,‖deriv a w‖)≤V) :
    ‖∫w in u..v,Complex.exp ((CoshLogMellinPhase.phase T y w:ℂ)*I) • a w‖≤
      8*Real.cosh W*(M+V)*R/Real.sqrt |y| := by
  apply (interval_bound hy hR hRW huv hsupport ha hi hb).trans
  calc
    _ ≤ 8*(Real.cosh W*R/Real.sqrt |y|)*(M+V) := by
      gcongr
      exact CoshLogMellinFixedCap.decay_factor W hy hR
    _ = _ := by ring

end DirichletWeylBound.VectorCoshLogMellinCap
