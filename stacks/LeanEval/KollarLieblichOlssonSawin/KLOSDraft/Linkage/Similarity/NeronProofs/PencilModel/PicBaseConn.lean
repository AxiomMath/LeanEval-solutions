module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicBaseIrr
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes
public import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineProperties

set_option maxSynthPendingDepth 3

/-! Helper lemmas for `PicBase`: the base change `T_K` of a Néron setting is connected. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron KLOS.Descent

universe u

namespace KLOS.Lsim

theorem p1_toSpec_eq (k : Type u) [Field k] :
    P1.toSpec k = Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k 1 := by
  unfold P1.toSpec KLOS.LeanEvalDefs.projToSpec
    Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
  simp [GradedRing.projZeroRingHom']
  have hmem : (MvPolynomial.C r : MvPolynomial (Fin (1 + 1)) k) ∈
      Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k 1 0 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ _)
  change MvPolynomial.C r = GradedRing.projZeroRingHom
    (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k 1) (MvPolynomial.C r)
  rw [GradedRing.projZeroRingHom_apply, DirectSum.decompose_of_mem_same _ hmem]

theorem p1_geometricallyIrreducible (k : Type u) [Field k] :
    GeometricallyIrreducible (P1.toSpec k) := by
  have := (smooth_geometricallyIrreducible_genus_odd_of_iso_projectiveLine (k := k)
    (P1.toSpec k) (Iso.refl _) (by rw [p1_toSpec_eq]; exact Category.id_comp _)).2.1
  exact this

theorem irreducibleSpace_of_isOpenImmersion {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f]
    [IrreducibleSpace B] [Nonempty A] : IrreducibleSpace A := by
  have h := f.isOpenEmbedding
  haveI : PreirreducibleSpace A := ⟨by
    simpa using (IrreducibleSpace.isIrreducible_univ B).isPreirreducible.preimage h⟩
  exact { toPreirreducibleSpace := inferInstance, toNonempty := inferInstance }

theorem geometricallyConnected_comp_openImmersion {A P S : Scheme.{u}} (j : A ⟶ P) (q : P ⟶ S)
    [IsOpenImmersion j] [GeometricallyIrreducible q] [Surjective (j ≫ q)] :
    GeometricallyConnected (j ≫ q) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun L _ y => ?_⟩
  have e := pullbackRightPullbackFstIso q y j
  have hirr : IrreducibleSpace (pullback q y : Scheme.{u}) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace.{u} _ _ _ (.of_hasPullback _ _)
  haveI : Nonempty (pullback (j ≫ q) y : Scheme.{u}) := by
    obtain ⟨x, _⟩ := (pullback.snd (j ≫ q) y).surjective (Classical.arbitrary (Spec (.of L)))
    exact ⟨x⟩
  haveI : Nonempty (pullback j (pullback.fst q y) : Scheme.{u}) := ⟨e.inv (Classical.arbitrary _)⟩
  rw [← e.hom.homeomorph.connectedSpace_iff]
  haveI := irreducibleSpace_of_isOpenImmersion (pullback.snd j (pullback.fst q y))
  infer_instance

theorem connectedSpace_baseChangeK {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k}
    {π : T ⟶ U} (h : Setting k U T j π) (K : Type u) [Field K] [Algebra k K] :
    ConnectedSpace (baseChangeK (j ≫ P1.toSpec k) π K : Scheme.{u}) := by
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  haveI := p1_geometricallyIrreducible k
  haveI : Surjective (j ≫ P1.toSpec k) := ⟨fun x => by
    obtain ⟨u⟩ := ‹Nonempty U›
    refine ⟨u, Subsingleton.elim _ _⟩⟩
  haveI hp : GeometricallyConnected (j ≫ P1.toSpec k) :=
    geometricallyConnected_comp_openImmersion j (P1.toSpec k)
  haveI hπ : GeometricallyConnected π := ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr
    fun L _ y => h.connected L y⟩
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : Flat π := inferInstance
  haveI : LocallyOfFinitePresentation π := inferInstance
  haveI : UniversallyOpen π := UniversallyOpen.of_flat π
  haveI : Smooth (P1.toSpec k) := by
    rw [p1_toSpec_eq]; exact Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 1
  haveI : Flat (j ≫ P1.toSpec k) := inferInstance
  haveI : LocallyOfFinitePresentation (j ≫ P1.toSpec k) := inferInstance
  haveI : UniversallyOpen (j ≫ P1.toSpec k) := UniversallyOpen.of_flat _
  haveI : GeometricallyConnected (π ≫ j ≫ P1.toSpec k) := GeometricallyConnected.comp π _
  haveI : ConnectedSpace (Spec (CommRingCat.of K)) := inferInstance
  unfold baseChangeK
  infer_instance

end KLOS.Lsim

end
