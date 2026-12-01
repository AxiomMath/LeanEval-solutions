module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinEntireIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinSpatial
open Complex UpperHalfPlane MeasureTheory Set
open BinaryThetaDecay BinaryThetaInversion BinaryEpsteinContinuation
variable (q : ℕ) [NeZero q]

lemma continuous_entire (A : (Fin 2→Fin q)→ℂ) :
    Continuous (fun p : ℍ × ℂ =>entire q A p.1 p.2) := by
  simp_rw [BinaryEpsteinEntireIntegral.entire_eq]
  exact (BinaryEpsteinTailIntegral.continuous_value q A).add
    (continuous_const.mul ((BinaryEpsteinTailIntegral.continuous_value q (transform q A)).comp
      (continuous_fst.prodMk (continuous_const.sub continuous_snd))))

/-- The actual completed binary theta family is jointly continuous off its two retained poles. -/
lemma continuousAt_completed (A : (Fin 2→Fin q)→ℂ) (z : ℍ) {s : ℂ}
    (hs : s≠0) (hs1 : s≠1) :
    ContinuousAt (fun p : ℍ × ℂ =>completed q A p.1 p.2) (z,s) := by
  simp_rw [completed_eq]
  exact (((continuous_entire q A).continuousAt).sub
    ((continuousAt_const.div continuousAt_snd hs).mul continuousAt_const)).sub
    ((continuousAt_const.div (continuousAt_const.sub continuousAt_snd)
      (sub_ne_zero.mpr hs1.symm)).mul continuousAt_const)

/-- Spatial continuity is valid even at the defined totalized values of the two poles. -/
lemma continuous_spatial (A : (Fin 2→Fin q)→ℂ) (s : ℂ) :
    Continuous (fun z : ℍ=>completed q A z s) := by
  simp_rw [completed_eq]
  exact (((continuous_entire q A).comp (continuous_id.prodMk continuous_const)).sub
    continuous_const).sub continuous_const

lemma compact_bound (A : (Fin 2→Fin q)→ℂ) {K : Set ℍ} (hK : IsCompact K)
    {S : Set ℂ} (hS : IsCompact S) (hS0 : ∀ s∈S,s≠0) (hS1 : ∀ s∈S,s≠1) :
    ∃ C : ℝ, 0≤C ∧ ∀ z∈K,∀ s∈S,‖completed q A z s‖≤C := by
  have hc : ContinuousOn (fun p : ℍ × ℂ =>completed q A p.1 p.2) (K×ˢS) := by
    intro p hp
    exact (continuousAt_completed q A p.1 (hS0 p.2 hp.2) (hS1 p.2 hp.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod hS).exists_bound_of_continuousOn hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz s hs
  exact (hC (z,s) ⟨hz,hs⟩).trans (le_max_left _ _)

end DirichletWeylBound.BinaryEpsteinSpatial
