module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointCodimension

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for `Core/Uncountable.lean` (N-U1)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem exists_isClosed_singleton (hX : NPVar X k f) : ∃ x : X, IsClosed ({x} : Set X) := by
  haveI := hX.irreducible
  haveI := hX.isProper
  haveI : CompactSpace X := by
    rw [compactSpace_iff_quasiCompact]
    rw [← Limits.terminal.comp_from f]
    haveI : QuasiCompact f := inferInstance
    infer_instance
  obtain ⟨x, _, hx⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := X))
  exact ⟨x, hx⟩

theorem one_le_dim_of_isTPencil (hX : NPVar X k f) {𝒟 : Set (Set (CodimOne X))}
    (h𝒟 : IsTPencil 𝒟) : (1 : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨B, hB⟩ := h𝒟
  obtain ⟨x, hx⟩ := exists_isClosed_singleton hX
  obtain ⟨D, -, hD⟩ := hB.cover x hx
  simp only [tSupp, Set.mem_iUnion] at hD
  obtain ⟨y, -, -⟩ := hD
  have := coheight_le_topologicalKrullDim y.1
  rw [y.2] at this
  simpa using this

end KLOS.Pcore

end
