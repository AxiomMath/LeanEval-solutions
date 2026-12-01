module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.TensorFields
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Defs

set_option maxSynthPendingDepth 3

/-!
# Irreducible sets have irreducible preimage under algebraically closed field extension (D1)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct

universe u

namespace KLOS.Chow.N1.Calc.BaseChange

open KLOS.Chow.N1

/-- Spec of an extension of an algebraically closed field is geometrically irreducible. -/
theorem geometricallyIrreducible_spec_map (Ω Ω' : Type u) [Field Ω] [IsAlgClosed Ω] [Field Ω']
    (τ : Ω →+* Ω') : GeometricallyIrreducible (Spec.map (CommRingCat.ofHom τ)) := by
  refine ⟨?_⟩
  intro K _ y Z fst snd hpb
  obtain ⟨g, rfl⟩ := Spec.map_surjective y
  letI : Algebra Ω Ω' := τ.toAlgebra
  letI : Algebra Ω K := (CommRingCat.Hom.hom g).toAlgebra
  have e : Z ≅ Spec (CommRingCat.of (Ω' ⊗[Ω] K)) :=
    hpb.isoPullback ≪≫ pullbackSpecIso Ω Ω' K
  haveI : IsDomain (Ω' ⊗[Ω] K) := isDomain_tensor_fields Ω Ω' K
  haveI : IrreducibleSpace (Spec (CommRingCat.of (Ω' ⊗[Ω] K))) := inferInstance
  exact Function.Surjective.irreducibleSpace (X := Spec (CommRingCat.of (Ω' ⊗[Ω] K)))
    (Scheme.homeoOfIso e).symm.continuous (Scheme.homeoOfIso e).symm.surjective

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem xmap_fst {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) : xmap f φ ≫ pullback.fst f (specOver k A) = pullback.fst f (specOver k B) := by
  simp [xmap]

theorem xmap_snd {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) : xmap f φ ≫ pullback.snd f (specOver k A) =
      pullback.snd f (specOver k B) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  simp [xmap]

/-- `X_B = X_A ×_{Spec A} Spec B`. -/
theorem isPullback_xmap {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) :
    IsPullback (xmap f φ) (pullback.snd f (specOver k B)) (pullback.snd f (specOver k A))
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  have hc : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ specOver k A = specOver k B := by
    unfold specOver
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x => φ.commutes x)
  refine IsPullback.of_right (h₁₂ := pullback.fst f (specOver k A)) (v₁₂ := pullback.snd f (specOver k A))
    (v₁₃ := f) (h₂₂ := specOver k A) ?_ (xmap_snd φ) (IsPullback.of_hasPullback _ _)
  rw [xmap_fst, hc]
  exact IsPullback.of_hasPullback _ _

/-- **(D1)** an irreducible subset of `X_Ω` has irreducible preimage in `X_{Ω'}`. -/
theorem isIrreducible_preimage_xmap
    (Ω Ω' : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra k Ω']
    (τ : Ω →ₐ[k] Ω') {Γ : Set (XA f Ω)} (hirr : IsIrreducible Γ) :
    IsIrreducible (xmap f τ ⁻¹' Γ) := by
  have hpb := isPullback_xmap (f := f) τ
  haveI : GeometricallyIrreducible (Spec.map (CommRingCat.ofHom τ.toRingHom)) :=
    geometricallyIrreducible_spec_map Ω Ω' τ.toRingHom
  haveI : UniversallyOpen (Spec.map (CommRingCat.ofHom τ.toRingHom)) := inferInstance
  haveI : GeometricallyIrreducible (xmap f τ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip ‹_›
  haveI : UniversallyOpen (xmap f τ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip ‹_›
  exact Scheme.Hom.isIrreducible_preimage (xmap f τ) (Scheme.Hom.isOpenMap _) hirr

end KLOS.Chow.N1.Calc.BaseChange

end
