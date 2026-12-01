module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Set MeasureTheory
namespace DirichletWeylBound.CompactCutoffMass

/-- The true L1 mass of a bounded compact cutoff is at most its support length times its bound. -/
theorem bound {E : Type*} [NormedAddCommGroup E] {κ : ℝ → E} (hκ : Continuous κ)
    (hκc : HasCompactSupport κ) {R B : ℝ} (hR : 0≤R)
    (hs : Function.support κ ⊆ Icc (-R) R) (hb : ∀v,‖κ v‖≤B) :
    (∫v : ℝ,‖κ v‖)≤2*B*R := by
  have hi := (hκ.integrable_of_hasCompactSupport (μ := volume) hκc).norm
  have hz (v : ℝ) (hv : v∉Icc (-R) R) : ‖κ v‖=0 := by
    have hh : κ v=0 := by by_contra hn;exact hv (hs hn)
    simp [hh]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ∫_v : ℝ in Icc (-R) R,B := setIntegral_mono_on hi.integrableOn
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc (fun v _ => hb v)
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
      ring

lemma rescale (κ : ℝ → ℂ) (R : ℝ) :
    (∫v : ℝ,‖κ (v/R)‖)=|R| *(∫v : ℝ,‖κ v‖) := by
  simpa only [smul_eq_mul] using Measure.integral_comp_div (fun v : ℝ => ‖κ v‖) R

end DirichletWeylBound.CompactCutoffMass
