module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# `SmoothAt` is membership in the smooth locus
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.S16

variable {k : Type u} [Field k] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g]

theorem smoothAt_iff_mem_smoothLocus (y : Y) :
    KLOS.Bertini.SmoothAt g y ↔ y ∈ g.smoothLocus := by
  constructor
  · rintro ⟨U, hyU, hU⟩
    have h1 := Scheme.Hom.preimage_smoothLocus_eq U.ι g
    have h2 : (U.ι ≫ g).smoothLocus = ⊤ := Scheme.Hom.smoothLocus_eq_top _
    rw [← h1] at h2
    have : (⟨y, hyU⟩ : U) ∈ U.ι ⁻¹ᵁ g.smoothLocus := by rw [h2]; trivial
    exact this
  · intro hy
    refine ⟨g.smoothLocus, hy, ?_⟩
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    ext x
    simp

end KLOS.Bertini.S16

end
