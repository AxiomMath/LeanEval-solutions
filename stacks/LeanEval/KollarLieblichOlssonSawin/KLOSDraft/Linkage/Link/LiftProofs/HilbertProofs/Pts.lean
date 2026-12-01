module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.Lift

set_option maxSynthPendingDepth 3

/-!
# A finite closed subscheme of a curve does not exhaust the curve
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift.HP

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- If `g : T ⟶ redSub C` is a closed immersion with `T` finite over `k` and `C` is closed irreducible of
dimension `1`, some point of `C` is not in the image of `T`.  (`range (g ≫ redSubι C)` is a finite set of
closed points: every point of `T` is closed -- `T` is finite over `k` -- and closed immersions are closed
maps; a finite closed irreducible set is a point, of dimension `0 ≠ 1`.) -/
theorem exists_mem_not_range [IsLocallyNoetherian X] (C : Set X) (hC : IsClosed C ∧ IsIrreducible C)
    (hCdim : topologicalKrullDim C = 1) {T : Scheme.{u}} (g : T ⟶ redSub C)
    [IsClosedImmersion g] [IsFinite (g ≫ redSubι C ≫ f)] :
    ∃ x ∈ C, x ∉ Set.range (g ≫ redSubι C) := by
  by_contra hcon
  push Not at hcon
  set h := g ≫ redSubι C with hh
  have : DiscreteTopology T :=
    AlgebraicGeometry.discreteTopology_of_isFinite_over_field k (g ≫ redSubι C ≫ f)
  have : CompactSpace T := by
    exact QuasiCompact.compactSpace_of_compactSpace (g ≫ redSubι C ≫ f)
  have hfin : Finite T := finite_of_compact_of_discrete
  have hcl : ∀ x ∈ C, IsClosed ({x} : Set X) := by
    intro x hx
    obtain ⟨t, ht⟩ := hcon x hx
    have : ({x} : Set X) = h '' {t} := by simp [ht]
    rw [this]
    exact (h.isClosedEmbedding.isClosedMap) _ (isClosed_discrete _)
  have hCfin : C.Finite := by
    have : C ⊆ Set.range h := hcon
    exact (Set.finite_range h).subset this
  have : Finite C := hCfin.to_subtype
  have : T1Space C := ⟨fun x => by
    have : ({x} : Set C) = Subtype.val ⁻¹' ({x.1} : Set X) := by ext; simp [Subtype.ext_iff]
    rw [this]; exact (hcl x.1 x.2).preimage continuous_subtype_val⟩
  have : DiscreteTopology C := inferInstance
  have h0 := topologicalKrullDim_zero_of_discreteTopology C
  rw [hCdim] at h0
  exact absurd h0 (by simp)

end KLOS.Link.Lift.HP

end
