module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Family.Univ
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Geom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.IrreducibleComponents

set_option maxSynthPendingDepth 3

/-!
# The fibre dictionary for the universal tuple family

For a rational tuple `s`, the fibre of `univMap` over the `k`-point of `s` is the
scheme-theoretic intersection `⋂ Z(sᵢ)`: its geometric irreducibility and its dimension are those
of `tupleIdeal L (sec ∘ s)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Tuple.Family

open KLOS.Lsim.Avoid KLOS.Bertini Stacks.Ample Stacks.Chow

theorem fiberDimension_toSpec {k : Type u} [Field k] {Z : Scheme.{u}} (g : Z ⟶ Spec (.of k))
    (p : Spec (.of k)) : g.fiberDimension p = topologicalKrullDim Z := by
  unfold Scheme.Hom.fiberDimension
  rw [(g.fiberHomeo p).isHomeomorph.topologicalKrullDim_eq]
  have : g ⁻¹' {p} = Set.univ := by
    ext z; simp [Subsingleton.elim (g z) p]
  rw [show topologicalKrullDim (g ⁻¹' {p} : Set Z) = topologicalKrullDim Z from ?_]
  rw [this]
  exact (Homeomorph.Set.univ Z).isHomeomorph.topologicalKrullDim_eq

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L] (V : LinSys f L) [FiniteDimensional k V] (c : ℕ)

theorem fiberDimension_univMap [IsProper f] (s : Fin c → V) (p : Spec (.of k)) :
    (univMap f L V c).fiberDimension (tuplePoint f (Lc L c) (Vc f L V c) s p) =
      topologicalKrullDim (((tupleIdeal L (fun i => sec (s i))).support : Set X)) := by
  obtain ⟨i, hi⟩ := isPullback_univMap f L V c s
  haveI := (finitePresentation_univMap f L V c).1
  haveI : LocallyOfFiniteType (univMap f L V c) := inferInstance
  have h1 := Scheme.Hom.fiberDimension_eq_of_isPullback hi
  have h2 := congrFun h1 p
  simp only [Function.comp_apply] at h2
  rw [← h2, fiberDimension_toSpec]
  set J := tupleIdeal L (fun i => sec (s i))
  rw [(J.subschemeι.isEmbedding.toHomeomorph).isHomeomorph.topologicalKrullDim_eq]
  rw [Scheme.IdealSheafData.range_subschemeι]

theorem geometricallyIrreducible_fiber_iff [IsProper f] (s : Fin c → V) (p : Spec (.of k)) :
    GeometricallyIrreducible ((univMap f L V c).fiberToSpecResidueField
        (tuplePoint f (Lc L c) (Vc f L V c) s p)) ↔
      GI f (tupleIdeal L (fun i => sec (s i))) := by
  obtain ⟨i, hi⟩ := isPullback_univMap f L V c s
  have h1 := geometricallyIrreducibleFiberLocus_eq_preimage_of_isPullback _ _ _ _ hi
  have h2 : p ∈ {y' | GeometricallyIrreducible
      (((tupleIdeal L (fun i => sec (s i))).subschemeι ≫ f).fiberToSpecResidueField y')} ↔
      tuplePoint f (Lc L c) (Vc f L V c) s p ∈ {y | GeometricallyIrreducible
        ((univMap f L V c).fiberToSpecResidueField y)} := by
    rw [h1]; rfl
  refine h2.symm.trans ?_
  have e : GeometricallyIrreducible ((tupleIdeal L (fun i => sec (s i))).subschemeι ≫ f) ↔
      GeometricallyIrreducible
        (((tupleIdeal L (fun i => sec (s i))).subschemeι ≫ f).fiberToSpecResidueField p) :=
    (GeometricallyIrreducible.iff_geometricallyIrreducible_fiber
      (f := (tupleIdeal L (fun i => sec (s i))).subschemeι ≫ f)).trans
      ⟨fun H => H p, fun H q => by rwa [Subsingleton.elim q p]⟩
  exact e.symm

end KLOS.Bertini.Tuple.Family

end
