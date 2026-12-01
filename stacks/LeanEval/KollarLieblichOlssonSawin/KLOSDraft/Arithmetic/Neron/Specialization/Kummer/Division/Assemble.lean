module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Division.Yoneda
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Kummer.Division.Aff
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

set_option maxSynthPendingDepth 3

/-!
# Node KR-S2 (c): assembly of the division model from `[ℓ]` finite étale surjective
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.Division

/-- `Spec.map` is a bijection on homs (as a plain equivalence). -/
def specEquiv {R S : CommRingCat.{u}} : (R ⟶ S) ≃ (Spec S ⟶ Spec R) :=
  Equiv.ofBijective Spec.map ⟨fun _ _ h => Spec.map_inj.1 h, fun f => by
    obtain ⟨g, hg⟩ := Spec.map_surjective f
    exact ⟨g, hg⟩⟩

variable {A : Type u} [CommRing A]

/-- Ring maps `C →+* B` versus morphisms `Spec B ⟶ Spec C`. -/
def ringSpecEquiv (C B : Type u) [CommRing C] [CommRing B] :
    (C →+* B) ≃ (Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of C)) :=
  (Equiv.ofBijective (fun ρ => CommRingCat.ofHom ρ) ⟨fun _ _ h => congrArg (·.hom) h,
    fun g => ⟨g.hom, rfl⟩⟩ : (C →+* B) ≃ (CommRingCat.of C ⟶ CommRingCat.of B)).trans specEquiv

/-- `A`-algebra maps `C → B` versus `Spec A`-morphisms `Spec B ⟶ Spec C`. -/
def algSpecEquiv {C0 : CommRingCat.{u}} (φ : CommRingCat.of A ⟶ C0) (B : Type u) [CommRing B]
    [Algebra A B] :
    letI : Algebra A C0 := φ.hom.toAlgebra
    (C0 →ₐ[A] B) ≃ {s : Spec (CommRingCat.of B) ⟶ Spec C0 //
      s ≫ Spec.map φ = Spec.map (CommRingCat.ofHom (algebraMap A B))} :=
  letI : Algebra A C0 := φ.hom.toAlgebra
  let e1 : (C0 →ₐ[A] B) ≃ {ρ : C0 →+* B // ρ.comp φ.hom = algebraMap A B} :=
    { toFun a := ⟨a.toRingHom, a.comp_algebraMap⟩
      invFun ρ := { ρ.1 with commutes' := fun r => RingHom.congr_fun ρ.2 r }
      left_inv _ := rfl
      right_inv _ := rfl }
  e1.trans (Equiv.subtypeEquiv (ringSpecEquiv C0 B) (fun ρ => by
    show _ ↔ Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map φ = _
    rw [← Spec.map_comp, Spec.map_inj]
    constructor
    · intro h; ext x; exact RingHom.congr_fun h x
    · intro h; ext x; exact congrArg (fun g => g.hom x) h))

variable (J : Over (Spec (CommRingCat.of A))) [GrpObj J] (ℓ : ℕ)
  (c : Sections J)

/-- The data of a division model (the fields of `DivisionModel`, which is defined later). -/
structure Model where
  C : Type u
  [commRing : CommRing C]
  [algebra : Algebra A C]
  [finite : Module.Finite A C]
  [etale : Algebra.Etale A C]
  rank_pos : 0 < Module.finrank A C
  pts : ∀ (B : Type u) [CommRing B] [Algebra A B], (C →ₐ[A] B) ≃
    {w : PtsAt J (algebraMap A B) // w ^ ℓ = PtsAt.ofSection J (algebraMap A B) c}
  natural : ∀ (B B' : Type u) [CommRing B] [Algebra A B] [CommRing B'] [Algebra A B']
    (ρ : B →ₐ[A] B') (φ : C →ₐ[A] B),
    (pts B' (ρ.comp φ)).1 = PtsAt.map J ρ.toRingHom ρ.comp_algebraMap (pts B φ).1

/-- The Yoneda equivalence for a ring `C0` with an iso `e : W_c ≅ Spec C0` over `Spec A`. -/
def ptsEquiv {C0 : CommRingCat.{u}} (φ : CommRingCat.of A ⟶ C0) (e : divScheme J ℓ c ≅ Spec C0)
    (he : e.hom ≫ Spec.map φ = divHom J ℓ c) (B : Type u) [CommRing B] [Algebra A B] :
    letI : Algebra A C0 := φ.hom.toAlgebra
    (C0 →ₐ[A] B) ≃ {w : PtsAt J (algebraMap A B) // w ^ ℓ = PtsAt.ofSection J (algebraMap A B) c} :=
  letI : Algebra A C0 := φ.hom.toAlgebra
  have hinv : e.inv ≫ divHom J ℓ c = Spec.map φ := by rw [← he]; simp
  let e3 : (Spec (CommRingCat.of B) ⟶ Spec C0) ≃ (Spec (CommRingCat.of B) ⟶ divScheme J ℓ c) :=
    { toFun s := s ≫ e.inv
      invFun t := t ≫ e.hom
      left_inv s := by simp
      right_inv t := by simp }
  (algSpecEquiv φ B).trans ((Equiv.subtypeEquiv e3 (fun s => by
    show _ ↔ (s ≫ e.inv) ≫ _ = _
    rw [Category.assoc, hinv])).trans (divEquiv (algebraMap A B)))

theorem ptsEquiv_natural {C0 : CommRingCat.{u}} (φ : CommRingCat.of A ⟶ C0)
    (e : divScheme J ℓ c ≅ Spec C0) (he : e.hom ≫ Spec.map φ = divHom J ℓ c)
    (B B' : Type u) [CommRing B] [Algebra A B] [CommRing B'] [Algebra A B']
    (ρ : B →ₐ[A] B') (a : (letI : Algebra A C0 := φ.hom.toAlgebra; C0 →ₐ[A] B)) :
    letI : Algebra A C0 := φ.hom.toAlgebra
    (ptsEquiv J ℓ c φ e he B' (ρ.comp a)).1 =
      PtsAt.map J ρ.toRingHom ρ.comp_algebraMap (ptsEquiv J ℓ c φ e he B a).1 := by
  letI : Algebra A C0 := φ.hom.toAlgebra
  ext
  simp [ptsEquiv, divEquiv, algSpecEquiv, ringSpecEquiv, specEquiv, PtsAt.map, ptsHom]
  change (Spec.map (CommRingCat.ofHom (ρ.comp a).toRingHom) ≫ e.inv) ≫ _ =
    ((Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom)) ≫
      e.inv) ≫ _
  rw [← Spec.map_comp]
  rfl

attribute [instance] Model.commRing Model.algebra Model.finite Model.etale

theorem exists_model [IsDomain A] [IsFinite (zmul J ℓ).left] [Etale (zmul J ℓ).left]
    [Surjective (zmul J ℓ).left] : Nonempty (Model J ℓ c) := by
  have : IsAffine (divScheme J ℓ c) := isAffine_of_isAffineHom (divHom J ℓ c)
  obtain ⟨C0, φ, e, he⟩ := exists_iso_spec (divHom J ℓ c)
  have hφ : Spec.map φ = e.inv ≫ divHom J ℓ c := by rw [← he]; simp
  have h1 : IsFinite (divHom J ℓ c) := inferInstance
  have h2 : Etale (divHom J ℓ c) := inferInstance
  have h3 : Surjective (divHom J ℓ c) := inferInstance
  have h1' : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  have h2' : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  have h3' : Surjective (Spec.map φ) := by rw [hφ]; infer_instance
  letI : Algebra A C0 := φ.hom.toAlgebra
  have hfin : Module.Finite A C0 := RingHom.finite_algebraMap.1 ((IsFinite.SpecMap_iff φ).1 h1')
  have het : Algebra.Etale A C0 :=
    RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 h2')
  have hnt : Nontrivial C0 := by
    obtain ⟨y, -⟩ := h3'.surj (Classical.arbitrary (Spec (CommRingCat.of A)))
    exact PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨y⟩
  have hrk : 0 < Module.finrank A C0 := Module.finrank_pos
  exact ⟨{ C := C0, rank_pos := hrk, pts := ptsEquiv J ℓ c φ e he, natural := ptsEquiv_natural J ℓ c φ e he }⟩

end KLOS.Neron.Spec.Division
end
