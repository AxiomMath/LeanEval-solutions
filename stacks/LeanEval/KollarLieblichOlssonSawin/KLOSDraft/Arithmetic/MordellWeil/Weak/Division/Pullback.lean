module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Division.Assemble
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Division.Zmul

set_option maxSynthPendingDepth 3

/-!
# Division schemes over a ring `A₁` for a point `gam ∈ J(A₁)` of an abelian scheme `J / Spec A₀`

Generalisation of `KLOS.Neron.Spec.Division` (files `Yoneda`, `Assemble`), adapted from them: the
base is `Spec A₀`, the point `gam : PtsAt J ψ = J(A₁)` for a ring map `ψ : A₀ → A₁`, and the division
scheme `W_gam = J ×_{[ℓ], J, gam} Spec A₁` is a base change of `[ℓ] : J → J`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec (PtsAt)
open KLOS.Neron.Spec.Division (zmul pts_pow_eq specEquiv ringSpecEquiv algSpecEquiv exists_iso_spec)

universe u

namespace KLOS.MordellWeil.Weak.Division

variable {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] {ψ : A₀ →+* A₁}
  (J : Over (Spec (CommRingCat.of A₀))) [GrpObj J] (ℓ : ℕ) (gam : PtsAt J ψ)

/-- The division scheme `W_gam = J ×_{[ℓ], J, gam} Spec A₁`. -/
abbrev divScheme : Scheme.{u} := pullback (zmul J ℓ).left gam.left

/-- Structure map `W_gam → Spec A₁`. -/
abbrev divHom : divScheme J ℓ gam ⟶ Spec (CommRingCat.of A₁) := pullback.snd _ _

theorem fst_hom : pullback.fst (zmul J ℓ).left gam.left ≫ J.hom =
    divHom J ℓ gam ≫ Spec.map (CommRingCat.ofHom ψ) := by
  have h1 : (zmul J ℓ).left ≫ J.hom = J.hom := Over.w (zmul J ℓ)
  have h2 : gam.left ≫ J.hom = Spec.map (CommRingCat.ofHom ψ) := Over.w gam
  rw [← h1, ← Category.assoc, pullback.condition, Category.assoc, h2]

variable {J ℓ gam}

/-- Points of the division scheme versus `ℓ`-th roots of `gam`. -/
def divEquiv {B : Type u} [CommRing B] (φ : A₁ →+* B) :
    {t : Spec (CommRingCat.of B) ⟶ divScheme J ℓ gam // t ≫ divHom J ℓ gam =
      Spec.map (CommRingCat.ofHom φ)} ≃
    {w : PtsAt J (φ.comp ψ) // w ^ ℓ = PtsAt.map J φ rfl gam} where
  toFun t := ⟨Over.homMk (t.1 ≫ pullback.fst _ _) (by
      simp only [Over.mk_hom]
      rw [Category.assoc, fst_hom, ← Category.assoc, t.2, ← Spec.map_comp]; rfl), by
    rw [pts_pow_eq]
    ext
    simp only [Over.comp_left, Over.homMk_left, Category.assoc]
    show t.1 ≫ pullback.fst _ _ ≫ _ = Spec.map (CommRingCat.ofHom φ) ≫ gam.left
    rw [pullback.condition, ← Category.assoc, t.2]⟩
  invFun w := ⟨pullback.lift w.1.left (Spec.map (CommRingCat.ofHom φ)) (by
      have := congrArg (·.left) w.2
      simp only [pts_pow_eq, Over.comp_left] at this
      exact this), pullback.lift_snd _ _ _⟩
  left_inv t := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · rw [pullback.lift_snd]; exact t.2.symm
  right_inv w := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

end KLOS.MordellWeil.Weak.Division
end
