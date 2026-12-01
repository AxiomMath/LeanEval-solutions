module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CompactContinuedEisenstein
open Set

/-- Every compact subset of the actual upper half-plane lies in a positive closed height band. -/
lemma height_band {K : Set UpperHalfPlane} (hK : IsCompact K) :
    ∃ a b : ℝ, 0<a ∧ ∀ z∈K, z.im∈Icc a b := by
  by_cases hne : K.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hne UpperHalfPlane.continuous_im.continuousOn
    obtain ⟨w,hw,hmax⟩ := hK.exists_isMaxOn hne UpperHalfPlane.continuous_im.continuousOn
    exact ⟨z.im,w.im,z.im_pos,fun v hv => ⟨hmin hv,hmax hv⟩⟩
  · exact ⟨1,1,zero_lt_one,fun z hz => (hne ⟨z,hz⟩).elim⟩

end DirichletWeylBound.CompactContinuedEisenstein
