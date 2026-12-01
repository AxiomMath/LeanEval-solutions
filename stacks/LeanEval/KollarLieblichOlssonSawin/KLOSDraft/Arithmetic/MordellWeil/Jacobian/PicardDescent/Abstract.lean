module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.Glue
public import StacksFrontier.AlgebraicGeometry.BoundedFibreDescent.Effective
public import StacksFrontier.AlgebraicGeometry.Size.FlatSurjective

set_option maxSynthPendingDepth 3

/-!
# Descent of representability of an fppf sheaf along a finite locally free cover

Let `g : S' ⟶ S` be a finite locally free surjective morphism of the big fppf site `B`, `F` an
fppf sheaf on the big fppf site over `S` whose restriction along `Over.map g` is represented by
an `S'`-scheme `P'` of which any finite set of points over a point of `S` lies in an affine open.
Then `F` is representable.

The proof builds the descent datum of `P'` from the representation (a descent transport on test
schemes, `Move.lean`), descends it (Stacks 0CCI), shows that the descended scheme `W` lies in the
site and represents `F` (`Glue.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

theorem isRepresentable_of_descent
    (B : BigFppfSite.{u}) {S S' : Scheme.{u}} (hS : B.Contains S) (hS' : B.Contains S')
    (g : B.obj hS' ⟶ B.obj hS)
    [Surjective (B.inclusion.map g)] [Stacks.Morphisms.IsFiniteLocallyFree (B.inclusion.map g)]
    [LocallyOfFinitePresentation (B.inclusion.map g)]
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type (u + 1))
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {P' : BigFppfOver B S' hS'}
    (e : ((Over.map g).op ⋙ F).RepresentableBy P')
    (haff : ∀ (n : ℕ) (y : S) (v : Fin (n + 1) → B.inclusion.obj P'.left),
      (∀ i, (B.inclusion.map P'.hom ≫ B.inclusion.map g) (v i) = y) →
      ∃ U : (B.inclusion.obj P'.left).Opens, IsAffineOpen U ∧ ∀ i, v i ∈ U) :
    F.IsRepresentable := by
  haveI : Flat (B.inclusion.map g) := Stacks.Morphisms.IsFiniteLocallyFree.flat _
  have hD : (Ddat e).IsEffective :=
    DescentDatum.isEffective_of_forall_exists_isAffineOpen (Ddat e) haff
  obtain ⟨Q⟩ := DescentDatum.nonempty_descended_of_isEffective hD
  haveI : Surjective Q.proj := MorphismProperty.of_isPullback Q.isPullback inferInstance
  haveI : Flat Q.proj := MorphismProperty.of_isPullback Q.isPullback inferInstance
  haveI : Fact (IsTest B Q.base) := ⟨by
    exact Scheme.size_lt_of_flat_of_surjective_of_isStrongPrelimit B.cutoff_isStrongPrelimit Q.proj
      P'.left.property⟩
  obtain ⟨u, hu⟩ := exists_u e Q hF
  exact (representableBy_of_glue e Q u hF hu).isRepresentable

end KLOS.MordellWeil.Jacobian.PicDescent

end
