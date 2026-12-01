module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.AffineLine
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

set_option maxSynthPendingDepth 3

/-!
# `EtaFibreHtLine`: points of an open subset of `𝔸¹_K`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {K : Type u} [Field K]

/-- `𝔸¹_K` has dimension one. -/
theorem topologicalKrullDim_line : topologicalKrullDim 𝔸(PUnit.{u+1}; Spec (.of K)) = 1 := by
  haveI : SmoothOfRelativeDimension 1 (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) :=
    inferInstance
  have hl : LocallyOfFiniteType (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) :=
    inferInstance
  let x : 𝔸(PUnit.{u+1}; Spec (.of K)) := genericPoint _
  have h := topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field 1
    (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) x
  have h2 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible K
    𝔸(PUnit.{u+1}; Spec (.of K)) (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) x
  rw [h2, h]; rfl

theorem exists_ne_generic_mem (U : (𝔸(PUnit.{u+1}; Spec (.of K))).Opens) (hU : ∃ x, x ∈ U) :
    genericPoint 𝔸(PUnit.{u+1}; Spec (.of K)) ∈ U ∧
      ∃ θ ∈ U, θ ≠ genericPoint 𝔸(PUnit.{u+1}; Spec (.of K)) := by
  obtain ⟨x, hx⟩ := hU
  have hg : genericPoint 𝔸(PUnit.{u+1}; Spec (.of K)) ∈ U := by
    have := ((genericPoint_spec 𝔸(PUnit.{u+1}; Spec (.of K))).mem_open_set_iff
      (U := (U : Set _)) U.isOpen).2 ⟨x, Set.mem_univ _, hx⟩
    exact this
  refine ⟨hg, ?_⟩
  haveI : JacobsonSpace (Spec (.of K)) := inferInstance
  haveI : JacobsonSpace 𝔸(PUnit.{u+1}; Spec (.of K)) :=
    LocallyOfFiniteType.jacobsonSpace (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))
  obtain ⟨θ, hθU, hθc⟩ := nonempty_inter_closedPoints
    (X := 𝔸(PUnit.{u+1}; Spec (.of K))) (Z := (U : Set _)) ⟨x, hx⟩ U.isOpen.isLocallyClosed
  refine ⟨θ, hθU, ?_⟩
  intro heq
  have hc : IsClosed ({genericPoint 𝔸(PUnit.{u+1}; Spec (.of K))} : Set _) := heq ▸ hθc
  have h1 : ∀ z : 𝔸(PUnit.{u+1}; Spec (.of K)), z = genericPoint 𝔸(PUnit.{u+1}; Spec (.of K)) := by
    intro z
    have : z ∈ closure {genericPoint 𝔸(PUnit.{u+1}; Spec (.of K))} := by
      rw [(genericPoint_spec 𝔸(PUnit.{u+1}; Spec (.of K))).def]; trivial
    rw [hc.closure_eq] at this
    exact this
  haveI : Subsingleton 𝔸(PUnit.{u+1}; Spec (.of K)) := ⟨fun a b => (h1 a).trans (h1 b).symm⟩
  haveI : DiscreteTopology 𝔸(PUnit.{u+1}; Spec (.of K)) := by infer_instance
  have h0 := topologicalKrullDim_zero_of_discreteTopology 𝔸(PUnit.{u+1}; Spec (.of K))
  rw [topologicalKrullDim_line] at h0
  exact absurd h0 (by norm_num)

end KLOS.Lsim

end
