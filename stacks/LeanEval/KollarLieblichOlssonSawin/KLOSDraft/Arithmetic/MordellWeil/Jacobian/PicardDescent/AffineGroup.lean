module

public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.QuasiProjective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Jacobian.PicardDescent.AffineCompact

set_option maxSynthPendingDepth 3

/-!
# Finite sets of points of `Pic^d` lie in an affine open

`Pic^d ≅ Pic^0` is an algebraic group scheme over `k` (the Jacobian), hence quasi-projective
(Stacks 0BF7), so finite sets of points lie in affine opens (Stacks 01ZY).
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

include σ hσ in
/-- **The Jacobian `Pic^0` is quasi-projective over `k`** (Stacks 0BF7). -/
theorem isQuasiProjective_jacobian (htrans : Translates B hX hk f σ hσ) :
    IsQuasiProjective (jacobianGrp B hX hk f σ hσ).X.hom := by
  set J := (jacobianGrp B hX hk f σ hσ).X
  obtain ⟨-, hcpt, -⟩ := universallyClosed_picardSchemeDegreeComponent_zero' B hX hk f σ hσ
  haveI : SmoothOfRelativeDimension (genus (B.inclusion.map f)) J.hom :=
    smoothOfRelativeDimension_picardSchemeDegreeComponent' B hX hk f σ hσ htrans 0
  haveI : Smooth J.hom := SmoothOfRelativeDimension.smooth (genus (B.inclusion.map f)) _
  haveI : CompactSpace J.left := hcpt
  haveI : CompactSpace (Spec (.of k)) := inferInstance
  haveI : QuasiCompact J.hom := (quasiCompact_iff_compactSpace J.hom).2 hcpt
  exact isQuasiProjective_of_groupScheme_over_field (jacobianGrp B hX hk f σ hσ)

include σ hσ in
/-- Finite sets of points of each degree component `Pic^d` lie in an affine open. -/
theorem exists_isAffineOpen_degreeLocus'
    (htrans : Translates B hX hk f σ hσ)
    (d : ℤ) (E : Set (picardDegreeLocus B hX hk f σ hσ d).toScheme) (hE : E.Finite) :
    ∃ U : (picardDegreeLocus B hX hk f σ hσ d).toScheme.Opens, IsAffineOpen U ∧
      E ⊆ (U : Set _) := by
  obtain ⟨e⟩ := nonempty_picardSchemeDegreeComponent_zero_iso B hX hk f σ hσ d
  let e' : (jacobianGrp B hX hk f σ hσ).X.left ≅ (picardDegreeLocus B hX hk f σ hσ d).toScheme :=
    (Over.forget _ ⋙ B.inclusion).mapIso e
  obtain ⟨U, hU, hEU⟩ := exists_isAffineOpen_of_isQuasiProjective
    (jacobianGrp B hX hk f σ hσ).X.hom (isQuasiProjective_jacobian B hX hk f σ hσ htrans)
    (E := e'.hom ⁻¹' E) (hE.preimage e'.hom.homeomorph.injective.injOn)
  refine ⟨e'.inv ⁻¹ᵁ U, hU.preimage_of_isIso e'.inv, fun x hx => ?_⟩
  apply hEU
  show e'.hom (e'.inv x) ∈ E
  rw [← Scheme.Hom.comp_apply, e'.inv_hom_id]
  exact hx

end KLOS.MordellWeil.Jacobian.PicDescent

end
