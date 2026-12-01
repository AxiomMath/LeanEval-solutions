module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ClosedSpanAnnihilator
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Annihilation of the generators is equivalent to orthogonality to their linear span. -/
theorem mem_span_orthogonal_iff (s : Set E) (F : E) :
    F ∈ (Submodule.span 𝕜 s)ᗮ ↔ ∀ u ∈ s, inner 𝕜 F u = 0 := by
  rw [Submodule.mem_orthogonal']
  change (Submodule.span 𝕜 s ≤ (innerSL 𝕜 F).ker) ↔ _
  rw [Submodule.span_le]
  rfl

/-- A complete identification of the annihilator identifies the closed span itself. -/
theorem closure_eq_orthogonal [CompleteSpace E] (s : Set E) (S : Submodule 𝕜 E)
    (h : ∀ F : E, (∀ u ∈ s, inner 𝕜 F u = 0) ↔ F ∈ S) :
    (Submodule.span 𝕜 s).topologicalClosure = Sᗮ := by
  have he : (Submodule.span 𝕜 s)ᗮ = S := by
    ext F
    exact (mem_span_orthogonal_iff s F).trans (h F)
  rw [← Submodule.orthogonal_orthogonal_eq_closure, he]

end DirichletWeylBound.ClosedSpanAnnihilator
