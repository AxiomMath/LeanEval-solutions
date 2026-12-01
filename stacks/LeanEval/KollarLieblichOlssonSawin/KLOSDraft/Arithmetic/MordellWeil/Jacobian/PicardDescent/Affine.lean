module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.PicardCurveRepresentable
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.Jacobian
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.DegreeComponentProper
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.AffineDegree

set_option maxSynthPendingDepth 3

/-!
# Finite sets of points of the Picard scheme lie in an affine open

For a pointed smooth projective curve satisfying the translation property `htrans`, the Picard
scheme is a disjoint union of quasi-projective schemes `Pic^d`, so any finite set of points lies
in an affine open.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.MordellWeil.Jacobian.PicDescent

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 _)

/-- **Finite sets of points of the Picard scheme lie in an affine open** (for a pointed curve with
the translation property).  Intended proof: the Picard scheme is smooth, the disjoint union of its
open-closed degree components `Pic^d`, each quasi-compact (image of `Hilb^d` for `d ≥ g`, translate
by `O(eσ)` otherwise) and isomorphic to the group scheme `Pic^0` (an algebraic group scheme, hence
quasi-projective by Stacks 0BF7); a finite subset of a quasi-projective scheme over a field lies in
an affine open (Stacks 01ZY); a finite disjoint union of affine opens is affine. -/
theorem exists_isAffineOpen_forall_mem_picardScheme
    (htrans : ∀ (T : BigFppfOver B (Spec (.of k)) hk)
      (ξ : (picardFunctor B hX hk f).obj (op T)) (t : (BigFppfOver.toScheme B _ hk).obj T),
      ∃ g, t ∈ curveNormalizedLocus B hX hk f σ hσ T
        ((translate B hX hk f g).hom.app (op T) ξ))
    {P : BigFppfOver B (Spec (.of k)) hk} (e : (picardFunctor B hX hk f).RepresentableBy P)
    (n : ℕ) (v : Fin (n + 1) → B.inclusion.obj P.left) :
    ∃ U : (B.inclusion.obj P.left).Opens, IsAffineOpen U ∧ ∀ i, v i ∈ U := by
  haveI : (picardFunctor B hX hk f).IsRepresentable := ⟨⟨P, ⟨e⟩⟩⟩
  let eP : P ≅ picardSchemeOver B hX hk f :=
    e.uniqueUpToIso (picardFunctor B hX hk f).representableBy
  let φ : B.inclusion.obj P.left ≅ picardScheme B hX hk f :=
    (Over.forget _ ⋙ B.inclusion).mapIso eP
  obtain ⟨U, hU, hv⟩ := exists_isAffineOpen_forall_mem_picardScheme_of_degreeComponents B hX hk f
    σ hσ (fun d E hE => exists_isAffineOpen_degreeLocus B hX hk f σ hσ htrans d E hE)
    (fun i => φ.hom (v i))
  refine ⟨φ.hom ⁻¹ᵁ U, ?_, fun i => hv i⟩
  exact hU.preimage_of_isIso φ.hom

end KLOS.MordellWeil.Jacobian.PicDescent

end
