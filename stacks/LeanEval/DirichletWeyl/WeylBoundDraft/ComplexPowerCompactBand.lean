module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ComplexPowerCompactBand
open Complex Set

/-- Uniform actual complex-power bounds on compact spectral sets and positive closed height bands. -/
lemma bound {S : Set ℂ} (hS : IsCompact S) {a b : ℝ} (ha : 0<a) :
    ∃ B : ℝ, 0≤B ∧ ∀ s∈S, ∀ y∈Icc a b, ‖(y:ℂ)^s‖≤B := by
  have hc : ContinuousOn (fun v : ℂ × ℝ => (v.2:ℂ)^v.1) (S ×ˢ Icc a b) := by
    apply ContinuousOn.cpow (by fun_prop) (by fun_prop)
    intro v hv
    exact Complex.ofReal_mem_slitPlane.mpr (ha.trans_le hv.2.1)
  obtain ⟨B,hB⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨max B 0,le_max_right _ _,fun s hs y hy => (hB (s,y) ⟨hs,hy⟩).trans (le_max_left _ _)⟩

end DirichletWeylBound.ComplexPowerCompactBand
