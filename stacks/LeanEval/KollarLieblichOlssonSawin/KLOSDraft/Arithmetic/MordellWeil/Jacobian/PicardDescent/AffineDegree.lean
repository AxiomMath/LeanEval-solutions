module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.AffineGroup

set_option maxSynthPendingDepth 3

/-!
# Finite sets of points of `Pic^d` lie in an affine open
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
  [(picardFunctor B hX hk f).IsRepresentable]

/-- Finite sets of points of each degree component `Pic^d` lie in an affine open. -/
theorem exists_isAffineOpen_degreeLocus
    (htrans : ∀ (T : BigFppfOver B (Spec (.of k)) hk)
      (ξ : (picardFunctor B hX hk f).obj (op T)) (t : (BigFppfOver.toScheme B _ hk).obj T),
      ∃ g, t ∈ curveNormalizedLocus B hX hk f σ hσ T
        ((translate B hX hk f g).hom.app (op T) ξ))
    (d : ℤ) (E : Set (picardDegreeLocus B hX hk f σ hσ d).toScheme) (hE : E.Finite) :
    ∃ U : (picardDegreeLocus B hX hk f σ hσ d).toScheme.Opens, IsAffineOpen U ∧
      E ⊆ (U : Set _) :=
  exists_isAffineOpen_degreeLocus' B hX hk f σ hσ htrans d E hE

end KLOS.MordellWeil.Jacobian.PicDescent

end
