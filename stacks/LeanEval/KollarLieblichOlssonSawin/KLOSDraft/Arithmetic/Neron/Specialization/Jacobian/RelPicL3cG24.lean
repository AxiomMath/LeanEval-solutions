module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# G2.4: a morphism of abelian varieties multiplicative on `M`-points is a homomorphism

Route: `χ_* : A(M) → B(M)` is multiplicative, hence sends `1` to `1`; precomposing with the
iso `𝟙_ ≅ Over.mk (Spec.map (𝟙 M))` gives `η[A] ≫ χ = η[B]`; then rigidity
`KLOS.AV.isMonHom_of_unit_comp` (abelian varieties are commutative:
`isCommMonObj_of_isProper_of_geometricallyIntegral`).
-/

@[expose] public noncomputable section

open scoped CategoryTheory.MonObj
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory

universe u

namespace KLOS.Neron.Spec.R2

theorem unit_comp_of_pts_mul {M : Type u} [Field M]
    {A B : Over (Spec (CommRingCat.of M))} [GrpObj A] [GrpObj B] (χ : A ⟶ B)
    (hmul : ∀ a a' : PtsAt A (RingHom.id M), (a * a') ≫ χ = (a ≫ χ) * (a' ≫ χ)) :
    η[A] ≫ χ = η[B] := by
  let X : Over (Spec (CommRingCat.of M)) := Over.mk (Spec.map (CommRingCat.ofHom (RingHom.id M)))
  let iu : 𝟙_ (Over (Spec (CommRingCat.of M))) ⟶ X := Over.homMk (𝟙 _) (by
    simp [X])
  have h1 : (1 : PtsAt A (RingHom.id M)) ≫ χ = 1 := by
    have := hmul 1 1
    simp only [mul_one] at this
    have h' : ((1 : PtsAt A (RingHom.id M)) ≫ χ) * ((1 : PtsAt A (RingHom.id M)) ≫ χ) =
        ((1 : PtsAt A (RingHom.id M)) ≫ χ) * 1 := by rw [mul_one]; exact this.symm
    exact mul_left_cancel h'
  have h2 : (1 : PtsAt A (RingHom.id M)) = toUnit X ≫ η[A] := Hom.one_def
  have h3 : (1 : PtsAt B (RingHom.id M)) = toUnit X ≫ η[B] := Hom.one_def
  rw [h2, h3, Category.assoc] at h1
  have := congrArg (iu ≫ ·) h1
  simpa using this

end KLOS.Neron.Spec.R2
