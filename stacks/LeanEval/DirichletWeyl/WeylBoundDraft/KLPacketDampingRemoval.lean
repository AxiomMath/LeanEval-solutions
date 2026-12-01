module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.KLPacketDampingRemoval
open Set Filter MeasureTheory
open scoped Topology ENNReal

def damped (e : ℝ) (U : ℝ → ℝ) (x : ℝ) : ℝ := x^(2*e)*U x

lemma tendsto_damped (U : ℝ → ℝ) {x : ℝ} (hx : 0<x) :
    Tendsto (fun e => damped e U x) (𝓝[>] (0:ℝ)) (𝓝 (U x)) := by
  have hc : Continuous (fun e:ℝ => x^(2*e)*U x) := by fun_prop (disch := positivity)
  simpa [damped] using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds

lemma dominated {e x : ℝ} (he : 0<e) (he1 : e≤1) (hx : 0<x)
    {U : ℝ → ℝ} (hU : 0≤U x) :
    ‖damped e U x‖≤U x+damped 1 U x := by
  have hn : 0≤damped e U x := mul_nonneg (Real.rpow_nonneg hx.le _) hU
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  by_cases hx1 : x≤1
  · have hp : x^(2*e)≤1 := Real.rpow_le_one hx.le hx1 (by positivity)
    have hb : damped e U x≤U x := by simpa [damped] using mul_le_mul_of_nonneg_right hp hU
    exact hb.trans (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hx.le _) hU))
  · have hp : x^(2*e)≤x^(2*(1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) (by linarith)
    have hb : damped e U x≤damped 1 U x := mul_le_mul_of_nonneg_right hp hU
    exact hb.trans (le_add_of_nonneg_left hU)

/-- A finite positive-damping limit is the undamped integral. Fatou first proves integrability;
then the actual integrable dominator U+x²U justifies removal of damping. -/
theorem integral_of_damped_limit {U : ℝ → ℝ} {L : ℝ}
    (hU : ∀x:ℝ,0<x→0≤U x)
    (hi : ∀e:ℝ,0<e→IntegrableOn (damped e U) (Ioi 0))
    (hlim : Tendsto (fun e => ∫x:ℝ in Ioi 0,damped e U x) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    IntegrableOn U (Ioi 0) ∧ (∫x:ℝ in Ioi 0,U x)=L := by
  let η : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hηpos (n:ℕ) : 0<η n := by dsimp [η]; positivity
  have hη : Tendsto η atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hηpos⟩
  have hpoint : ∀ᵐ x:ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun n:ℕ => damped (η n) U x) atTop (𝓝 (U x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (tendsto_damped U hx).comp hη
  have heq (n:ℕ) : (∫⁻x:ℝ in Ioi 0,‖damped (η n) U x‖ₑ)=
      ENNReal.ofReal (∫x:ℝ in Ioi 0,damped (η n) U x) := by
    rw [←ofReal_integral_norm_eq_lintegral_enorm (hi _ (hηpos n))]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (hU x hx))
  have hnorm : Tendsto (fun n:ℕ => ∫⁻x:ℝ in Ioi 0,‖damped (η n) U x‖ₑ)
      atTop (𝓝 (ENNReal.ofReal L)) := by
    simp_rw [heq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim.comp hη)
  have hUi : IntegrableOn U (Ioi 0) :=
    MeasureTheory.integrable_of_tendsto hpoint (fun n => (hi _ (hηpos n)).aestronglyMeasurable)
      (by rw [hnorm.liminf_eq]; exact ENNReal.ofReal_ne_top)
  refine ⟨hUi,?_⟩
  have hlim' : Tendsto (fun e => ∫x:ℝ in Ioi 0,damped e U x)
      (𝓝[>] (0:ℝ)) (𝓝 (∫x:ℝ in Ioi 0,U x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => U x+damped 1 U x)
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact (hi e he).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with e he
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact dominated he.1 he.2.le hx (hU x hx)
    · exact hUi.add (hi 1 zero_lt_one)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact tendsto_damped U hx
  exact tendsto_nhds_unique hlim' hlim

end DirichletWeylBound.KLPacketDampingRemoval
