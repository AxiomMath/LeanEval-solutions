module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Division.Pullback
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Division.Aff
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

set_option maxSynthPendingDepth 3

/-!
# Assembly of the division model over `A₁` from `[ℓ]` finite étale surjective

Adapted from `KLOS.Neron.Spec.Division.exists_model` (`Division/Assemble.lean`).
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

/-- The data of a division model (the fields of `DivisionModel`, which is defined later). -/
structure Model where
  C : Type u
  [commRing : CommRing C]
  [algebra : Algebra A₁ C]
  [finite : Module.Finite A₁ C]
  [etale : Algebra.Etale A₁ C]
  pts : ∀ (B : Type u) [CommRing B] [Algebra A₁ B], (C →ₐ[A₁] B) ≃
    {w : PtsAt J ((algebraMap A₁ B).comp ψ) //
      w ^ ℓ = PtsAt.map J (algebraMap A₁ B) rfl gam}
  natural : ∀ (B B' : Type u) [CommRing B] [Algebra A₁ B] [CommRing B'] [Algebra A₁ B']
    (ρ : B →ₐ[A₁] B') (φ : C →ₐ[A₁] B),
    (pts B' (ρ.comp φ)).1 = PtsAt.map J ρ.toRingHom
      (by rw [← RingHom.comp_assoc]; congr 1; exact ρ.comp_algebraMap) (pts B φ).1

/-- The Yoneda equivalence for a ring `C0` with an iso `e : W_γ ≅ Spec C0` over `Spec A₁`. -/
def ptsEquiv {C0 : CommRingCat.{u}} (φ : CommRingCat.of A₁ ⟶ C0) (e : divScheme J ℓ gam ≅ Spec C0)
    (he : e.hom ≫ Spec.map φ = divHom J ℓ gam) (B : Type u) [CommRing B] [Algebra A₁ B] :
    letI : Algebra A₁ C0 := φ.hom.toAlgebra
    (C0 →ₐ[A₁] B) ≃ {w : PtsAt J ((algebraMap A₁ B).comp ψ) //
      w ^ ℓ = PtsAt.map J (algebraMap A₁ B) rfl gam} :=
  letI : Algebra A₁ C0 := φ.hom.toAlgebra
  have hinv : e.inv ≫ divHom J ℓ gam = Spec.map φ := by rw [← he]; simp
  let e3 : (Spec (CommRingCat.of B) ⟶ Spec C0) ≃ (Spec (CommRingCat.of B) ⟶ divScheme J ℓ gam) :=
    { toFun s := s ≫ e.inv
      invFun t := t ≫ e.hom
      left_inv s := by simp
      right_inv t := by simp }
  (algSpecEquiv φ B).trans ((Equiv.subtypeEquiv e3 (fun s => by
    show _ ↔ (s ≫ e.inv) ≫ _ = _
    rw [Category.assoc, hinv])).trans (divEquiv (algebraMap A₁ B)))

theorem ptsEquiv_natural {C0 : CommRingCat.{u}} (φ : CommRingCat.of A₁ ⟶ C0)
    (e : divScheme J ℓ gam ≅ Spec C0) (he : e.hom ≫ Spec.map φ = divHom J ℓ gam)
    (B B' : Type u) [CommRing B] [Algebra A₁ B] [CommRing B'] [Algebra A₁ B']
    (ρ : B →ₐ[A₁] B') (a : (letI : Algebra A₁ C0 := φ.hom.toAlgebra; C0 →ₐ[A₁] B)) :
    letI : Algebra A₁ C0 := φ.hom.toAlgebra
    (ptsEquiv J ℓ gam φ e he B' (ρ.comp a)).1 =
      PtsAt.map J ρ.toRingHom
        (by rw [← RingHom.comp_assoc]; congr 1; exact ρ.comp_algebraMap)
        (ptsEquiv J ℓ gam φ e he B a).1 := by
  letI : Algebra A₁ C0 := φ.hom.toAlgebra
  ext
  simp [ptsEquiv, divEquiv, algSpecEquiv, ringSpecEquiv, specEquiv, KLOS.Neron.Spec.PtsAt.map,
    KLOS.Neron.Spec.ptsHom]
  change (Spec.map (CommRingCat.ofHom (ρ.comp a).toRingHom) ≫ e.inv) ≫ _ =
    ((Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom)) ≫
      e.inv) ≫ _
  rw [← Spec.map_comp]
  rfl

attribute [instance] Model.commRing Model.algebra Model.finite Model.etale

theorem exists_model [IsFinite (zmul J ℓ).left] [Etale (zmul J ℓ).left]
    [Surjective (zmul J ℓ).left] : Nonempty (Model J ℓ gam) := by
  have : IsAffine (divScheme J ℓ gam) := isAffine_of_isAffineHom (divHom J ℓ gam)
  obtain ⟨C0, φ, e, he⟩ := exists_iso_spec (divHom J ℓ gam)
  have hφ : Spec.map φ = e.inv ≫ divHom J ℓ gam := by rw [← he]; simp
  have h1 : IsFinite (divHom J ℓ gam) := inferInstance
  have h2 : Etale (divHom J ℓ gam) := inferInstance
  have h1' : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  have h2' : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  letI : Algebra A₁ C0 := φ.hom.toAlgebra
  have hfin : Module.Finite A₁ C0 := RingHom.finite_algebraMap.1 ((IsFinite.SpecMap_iff φ).1 h1')
  have het : Algebra.Etale A₁ C0 :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 h2')
  exact ⟨{ C := C0, pts := ptsEquiv J ℓ gam φ e he, natural := ptsEquiv_natural J ℓ gam φ e he }⟩

end KLOS.MordellWeil.Weak.Division
end
