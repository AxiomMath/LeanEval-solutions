module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEulerClassification
import Mathlib.MeasureTheory.Covering.Besicovitch
import LeanEval.DirichletWeyl.WeylBoundDraft.EulerModelMass

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.EulerSmallUniqueness
open Set MeasureTheory WeakEulerClassification EulerModelMass
open scoped Topology

/-- A dyadic a^-2 squared-mass bound excludes the actual y^-2 Euler solution. -/
theorem negative_coefficient_zero (A B : ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (∫⁻ y in Icc a (2*a), ENNReal.ofReal (‖model A B y‖^2)) ≤ ENNReal.ofReal (K/a^2)) :
    B = 0 := by
  have hbound (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
      ‖B‖^2 ≤ 32*K*a + 2048*a^10*‖A‖^2 := by
    have hi := integral_bound A B ha (div_nonneg hK (sq_nonneg a)) (hb a ha ha1)
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      a*‖B‖^2 ≤ 32*a^4*(∫ y in Icc a (2*a), ‖model A B y‖^2) +
          2048*a^11*‖A‖^2 := coefficient_integral A B ha
      _ ≤ 32*a^4*(K/a^2) + 2048*a^11*‖A‖^2 := by
        exact add_le_add (mul_le_mul_of_nonneg_left hi (show 0 ≤ 32*a^4 by positivity)) le_rfl
      _ = a*(32*K*a + 2048*a^10*‖A‖^2) := by
        field_simp
  have ht : Filter.Tendsto (fun a : ℝ => 32*K*a + 2048*a^10*‖A‖^2)
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    have hc : Continuous (fun a : ℝ => 32*K*a + 2048*a^10*‖A‖^2) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
  have hle : ‖B‖^2 ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))]
      with a ha ha1
    exact hbound a ha ha1.le)
  have hn : ‖B‖ = 0 := by nlinarith [norm_nonneg B]
  exact norm_eq_zero.mp hn

end DirichletWeylBound.EulerSmallUniqueness
