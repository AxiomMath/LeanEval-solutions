module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.D1
public import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteOverDenseOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.DenseFlatLocus

set_option maxSynthPendingDepth 3

/-!
# Helpers for generic finiteness and flatness
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits

universe u

namespace KLOS.Chow.N2.BirFib

/-- Transport of a property closed under composition with isomorphisms along an `Arrow` iso. -/
theorem prop_arrow_iso {P : MorphismProperty Scheme.{u}}
    (hcomp : ∀ {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C), P a → P b → P (a ≫ b))
    (hiso : ∀ {A B : Scheme.{u}} (e : A ≅ B), P e.hom)
    {A B A' B' : Scheme.{u}} {g : A ⟶ B} {g' : A' ⟶ B'} (e : Arrow.mk g ≅ Arrow.mk g')
    (h : P g) : P g' := by
  let el : A ≅ A' := Arrow.leftFunc.mapIso e
  let er : B ≅ B' := Arrow.rightFunc.mapIso e
  have hw : el.hom ≫ g' = g ≫ er.hom := e.hom.w
  have : g' = el.inv ≫ g ≫ er.hom := by
    rw [← hw]; simp
  rw [this]
  exact hcomp _ _ (by simpa using hiso el.symm) (hcomp _ _ h (hiso er))

/-- A property of morphisms passes from `f ∣_ V` to `f ∣_ U` for `U ≤ V`. -/
theorem prop_restrict_of_le {P : MorphismProperty Scheme.{u}}
    (hcomp : ∀ {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C), P a → P b → P (a ≫ b))
    (hiso : ∀ {A B : Scheme.{u}} (e : A ≅ B), P e.hom)
    (hP : ∀ {A B : Scheme.{u}} (g : A ⟶ B) (W : B.Opens), P g → P (g ∣_ W))
    {X Y : Scheme.{u}} (f : X ⟶ Y) {V U : Y.Opens} (hUV : U ≤ V)
    (h : P (f ∣_ V)) : P (f ∣_ U) := by
  have h1 : P ((f ∣_ V) ∣_ (V.ι ⁻¹ᵁ U)) := hP _ _ h
  have h2 : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U := by
    ext x
    simp only [Scheme.Hom.coe_image, Set.mem_image, Scheme.Hom.coe_preimage, Set.mem_preimage,
      SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hUV hx⟩, hx, rfl⟩
  have h3 := prop_arrow_iso hcomp hiso (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U)) h1
  rwa [h2] at h3

/-- Generic finiteness and flatness (Stacks 0BAI, 052B). -/
theorem exists_dense_open_finite_flat' {V X : Scheme.{u}} [IsIntegral V] [IsIntegral X]
    (χ : V ⟶ X) [LocallyOfFiniteType χ] [QuasiCompact χ] [IsDominant χ]
    (hgen : ∀ x : V, χ x = genericPoint X → x = genericPoint V) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsFinite (χ ∣_ U) ∧ Flat (χ ∣_ U) ∧
      LocallyOfFinitePresentation (χ ∣_ U) := by
  have hcompX : (irreducibleComponents V).Finite := by
    simp [irreducibleComponents_eq_singleton]
  have hcompY : (irreducibleComponents X).Finite := by
    simp [irreducibleComponents_eq_singleton]
  have hgeneric : χ ⁻¹' genericPoints X = genericPoints V := by
    rw [genericPoints_eq_singleton (α := X), genericPoints_eq_singleton (α := V)]
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨hgen x, fun hx => hx ▸ ((tfae_isDominant_of_isIntegral χ).out 1 2).mp ‹IsDominant χ›⟩
  obtain ⟨V1, hV1d, hV1f⟩ := exists_dense_open_isFinite χ
    (genericPoints.finite hcompX) (genericPoints.finite hcompY) hgeneric (Or.inl inferInstance)
  obtain ⟨V2, hV2d, hV2fl, hV2fp⟩ := exists_dense_open_flat_finitePresentation_structureSheaf χ
  have hfl : Flat (χ ∣_ V2) := by rwa [← Scheme.Hom.resLE_eq_morphismRestrict]
  have hfp : LocallyOfFinitePresentation (χ ∣_ V2) := by
    rw [← Scheme.Hom.resLE_eq_morphismRestrict]; exact hV2fp.1
  refine ⟨V1 ⊓ V2, hV1d.inter_of_isOpen_left hV2d V1.isOpen, ?_, ?_, ?_⟩
  · exact prop_restrict_of_le (P := @IsFinite) (fun a b (_ : IsFinite a) (_ : IsFinite b) => inferInstance) (fun e => inferInstance) (fun g W (_ : IsFinite g) => inferInstance) χ inf_le_left hV1f
  · exact prop_restrict_of_le (P := @Flat) (fun a b (_ : Flat a) (_ : Flat b) => inferInstance) (fun e => inferInstance) (fun g W (_ : Flat g) => inferInstance) χ inf_le_right hfl
  · exact prop_restrict_of_le (P := @LocallyOfFinitePresentation) (fun a b (_ : LocallyOfFinitePresentation a) (_ : LocallyOfFinitePresentation b) => inferInstance) (fun e => inferInstance) (fun g W (_ : LocallyOfFinitePresentation g) => inferInstance) χ inf_le_right hfp

end KLOS.Chow.N2.BirFib
