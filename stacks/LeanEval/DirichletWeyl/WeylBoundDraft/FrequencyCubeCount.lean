module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrequencyLatticeTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrequencyCubeCount
open Real

/-- The original full integer frequency cube includes all zero planes. -/
lemma card {R : ℝ} (hR : 1≤R) : ((FrequencyLatticeTail.box R).card:ℝ)≤27*R^3 := by
  have hf : (0:ℤ)≤⌊R⌋ := Int.floor_nonneg.mpr (by linarith)
  have hc := Int.card_Icc_of_le (-⌊R⌋) ⌊R⌋ (by omega)
  have hc' : ((Finset.Icc (-⌊R⌋) ⌊R⌋).card:ℝ)=(⌊R⌋:ℝ)+1-(-(⌊R⌋:ℝ)) := by exact_mod_cast hc
  rw [FrequencyLatticeTail.box,Fintype.card_piFinset_const,Nat.cast_pow,hc']
  have hfloor := Int.floor_le R
  calc
    _ ≤ (3*R)^3 := by gcongr <;> linarith
    _ = _ := by ring

end DirichletWeylBound.FrequencyCubeCount
