module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPoints
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Setup

set_option maxSynthPendingDepth 3

/-!
# Uniqueness of the base locus of a t-pencil (cluster P-deg, leaf of 6.4.7)

`HP_proportional` quantifies the base locus `B` after `p, q`; this is legitimate because the base
locus of a t-pencil with infinitely many members is determined by the members
(`IsTPencilWith.base_unique`): for almost all pairs of distinct members `D ∩ D' = B`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.HP647

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- A t-pencil has infinitely many members: they cover the (dense) closed points, while any finite
union of members lies in a proper closed set (it misses the generic point). -/
theorem IsTPencilWith.infinite (hX : NPVar X k f) {𝒟 : Set (Set (CodimOne X))} {B : Set X}
    (h : IsTPencilWith 𝒟 B) : 𝒟.Infinite := by
  intro hfin
  haveI := hX.irreducible
  haveI := hX.isIntegral
  haveI := hX.isProper
  haveI : LocallyOfFiniteType f := inferInstance
  have hJ : JacobsonSpace X := jacobsonSpace_of_locallyOfFiniteType_field f
  set C : Set X := ⋃ D ∈ 𝒟, tSupp D with hC
  have hCclosed : IsClosed C := by
    refine hfin.isClosed_biUnion fun D hD => ?_
    have : (D : Set (CodimOne X)).Finite := (h.finite_nonempty D hD).1
    exact this.isClosed_biUnion fun y _ => isClosed_closure
  have hη : genericPoint X ∉ C := by
    intro hη
    simp only [hC, Set.mem_iUnion, tSupp] at hη
    obtain ⟨D, -, y, -, hy⟩ := hη
    have h1 : y.1 ⤳ genericPoint X := specializes_iff_mem_closure.mpr hy
    have h2 : genericPoint X ⤳ y.1 := genericPoint_specializes y.1
    have h3 : y.1 = genericPoint X := (h1.antisymm h2).eq
    have hy1 := y.2
    rw [h3] at hy1
    have h0 : coheight (genericPoint X) = 0 := by
      rw [Order.coheight_eq_zero]
      intro a ha
      exact genericPoint_specializes a
    rw [h0] at hy1
    exact absurd hy1 (by simp)
  obtain ⟨x, hxcl, hx⟩ : ∃ x : X, IsClosed ({x} : Set X) ∧ x ∉ C := by
    have hopen : IsOpen Cᶜ := hCclosed.isOpen_compl
    have hne : Cᶜ.Nonempty := ⟨_, hη⟩
    have hdense : Dense (closedPoints X) := by
      have := JacobsonSpace.closure_inter_closedPoints (X := X) (isClosed_univ)
      rw [Set.univ_inter] at this
      exact dense_iff_closure_eq.mpr this
    obtain ⟨x, hx1, hx2⟩ := hdense.inter_open_nonempty _ hopen hne
    exact ⟨x, mem_closedPoints_iff.mp hx2, hx1⟩
  obtain ⟨D, hD, hxD⟩ := h.cover x hxcl
  exact hx (Set.mem_biUnion hD hxD)

/-- The base locus of a t-pencil (with infinitely many members) is unique. -/
theorem IsTPencilWith.base_unique {𝒟 : Set (Set (CodimOne X))} {B B' : Set X}
    (hinf : 𝒟.Infinite) (h : IsTPencilWith 𝒟 B) (h' : IsTPencilWith 𝒟 B') : B = B' := by
  obtain ⟨F, hF, hFB⟩ := h.inter_eq
  obtain ⟨F', hF', hFB'⟩ := h'.inter_eq
  have hinf2 : (𝒟 \ (F ∪ F')).Infinite := hinf.diff (hF.union hF')
  obtain ⟨D, hD, D', hD', hne⟩ := hinf2.nontrivial
  have hD1 : D ∈ 𝒟 := hD.1
  have hD1' : D' ∈ 𝒟 := hD'.1
  have e1 := hFB D hD1 D' hD1' (fun h => hD.2 (Or.inl h)) (fun h => hD'.2 (Or.inl h)) hne
  have e2 := hFB' D hD1 D' hD1' (fun h => hD.2 (Or.inr h)) (fun h => hD'.2 (Or.inr h)) hne
  rw [← e1, ← e2]

end KLOS.HP647

end
