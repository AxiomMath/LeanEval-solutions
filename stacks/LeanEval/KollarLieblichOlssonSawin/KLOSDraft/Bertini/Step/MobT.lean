module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Step.MobCore

set_option maxSynthPendingDepth 3

/-!
# Point-closedness and the open complement of `closure P`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample
  Stacks.SectionsVanishingOnSubscheme KLOS.Bertini

universe u

namespace KLOS.Bertini.Step

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A point that is not closed lies outside the support of the vanishing ideal of `closure P`. -/
theorem notMem_support_of_not_isClosed (P : Set X) (hPf : P.Finite)
    (hPc : ∀ x ∈ P, IsClosed {x}) (x : X) (hx : ¬ IsClosed ({x} : Set X)) :
    x ∈ (Scheme.IdealSheafData.vanishingIdeal
      (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)).support.compl := by
  have hsupp := Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)
  have hPcl : IsClosed P := by
    have : P = ⋃ y ∈ P, {y} := by simp
    rw [this]
    exact hPf.isClosed_biUnion hPc
  intro hmem
  have : x ∈ closure P := by
    have := hmem
    change x ∈ ((Scheme.IdealSheafData.vanishingIdeal
      (⟨closure P, isClosed_closure⟩ : TopologicalSpace.Closeds X)).support : Set X) at this
    rw [hsupp] at this
    exact this
  rw [hPcl.closure_eq] at this
  exact hx (hPc x this)

theorem topologicalKrullDim_le_zero_of_subsingleton (T : Type*) [TopologicalSpace T]
    [Subsingleton T] : topologicalKrullDim T ≤ 0 := by
  unfold topologicalKrullDim
  haveI : Subsingleton (TopologicalSpace.IrreducibleCloseds T) := by
    refine ⟨fun a b => ?_⟩
    have h1 : (a : Set T) = Set.univ := Set.eq_univ_of_forall fun x =>
      by obtain ⟨y, hy⟩ := a.2.nonempty; rwa [Subsingleton.elim x y]
    have h2 : (b : Set T) = Set.univ := Set.eq_univ_of_forall fun x =>
      by obtain ⟨y, hy⟩ := b.2.nonempty; rwa [Subsingleton.elim x y]
    exact TopologicalSpace.IrreducibleCloseds.ext (h1.trans h2.symm)
  exact Order.krullDim_nonpos_of_subsingleton

end KLOS.Bertini.Step

end
