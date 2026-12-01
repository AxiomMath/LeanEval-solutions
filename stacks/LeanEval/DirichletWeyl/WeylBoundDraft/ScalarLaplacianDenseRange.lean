module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarSchwartzInverse
public import LeanEval.DirichletWeyl.WeylBoundDraft.SchwartzCompactGraph

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology
namespace DirichletWeylBound.ScalarLaplacianDenseRange
open ScalarSchwartzOperator

lemma schwartz_mem_closure {c : ℝ} (hc : 0<c) (f : SchwartzMap ℝ ℂ) :
    f.toLp 2 volume ∈ closure (Set.range (image c)) := by
  have ht := SchwartzCompactGraph.tendsto_lap c (ScalarSchwartzInverse.inverse c f)
  rw [ScalarSchwartzInverse.lap_inverse hc] at ht
  exact mem_closure_of_tendsto ht (Eventually.of_forall (fun n =>
    ⟨SchwartzCompactCutoff.approx (ScalarSchwartzInverse.inverse c f) n,rfl⟩))

/-- The actual positive Laplacian on globally smooth compactly supported tests has dense L² range. -/
theorem denseRange_image {c : ℝ} (hc : 0<c) : DenseRange (image c) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  intro f
  apply closure_minimal (s := Set.range (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)))
    (fun _ h => ?_) isClosed_closure (hd f)
  obtain ⟨g,rfl⟩ := h
  exact schwartz_mem_closure hc g

end DirichletWeylBound.ScalarLaplacianDenseRange
