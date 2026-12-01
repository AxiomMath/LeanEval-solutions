module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.AlbaneseUnique

set_option maxSynthPendingDepth 3

/-!
# Albanese / universal property of the Jacobian of a pointed curve (node AV-E)

Packaging of `AlbaneseUnique.exists_unique_hom_abelJacobi` for consumers (LNT).  `(X, f, σ)` is a
pointed proper smooth geometrically irreducible curve over a field `k`, and `J` a smooth
commutative group scheme representing the rigidified `Pic⁰_{X/k,σ}`
(`e : yonedaGrp.obj J ≅ functorZero f hdim σ hσ`; such `J` exists over a separably closed field by
Stacks 0B9Z / `PicardOfCurve`, and over any field modulo `MordellWeil/Jacobian/Model.lean`).

`jacobian_albanese`: `J` is an abelian variety, `abelJacobi σ = 0`, and every morphism `φ : X ⟶ A`
to an abelian variety with `φ(σ) = 0` is `h ∘ abelJacobi` for a unique homomorphism `h`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Stacks.RigidifiedPicard
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [Smooth f] [GeometricallyIrreducible f] [SmoothOfRelativeDimension 1 f] [IsCurve k f]
  (hdim : ∀ s, topologicalKrullDim ↥(f.fiber s) ≤ 1)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ f = 𝟙 _)
  {J : Grp (Over (Spec (.of k)))} (e : yonedaGrp.obj J ≅ functorZero f hdim σ hσ)
  [Smooth J.X.hom] [IsCommMonObj J.X]

/-- **Albanese property of the Jacobian of a pointed curve** (packaged form). -/
theorem jacobian_albanese (hdimX : topologicalKrullDim X ≤ 1) :
    IsAbelianVariety k J.X ∧
      sectionPoint f σ hσ (𝟙_ (Over (Spec (.of k)))) ≫ abelJacobi f hdim σ hσ e = η[J.X] ∧
      ∀ (A : Over (Spec (.of k))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety k A]
        (φ : Over.mk f ⟶ A), sectionPoint f σ hσ (𝟙_ (Over (Spec (.of k)))) ≫ φ = η[A] →
        ∃! h : J.X ⟶ A, IsMonHom h ∧ abelJacobi f hdim σ hσ e ≫ h = φ :=
  ⟨isAbelianVariety_of_iso_functorZero_field f hdim σ hσ e hdimX,
    sectionPoint_comp_abelJacobi f hdim σ hσ e,
    fun A _ _ _ φ hφ => exists_unique_hom_abelJacobi f hdim σ hσ e hdimX A φ hφ⟩

end KLOS.AV

end
