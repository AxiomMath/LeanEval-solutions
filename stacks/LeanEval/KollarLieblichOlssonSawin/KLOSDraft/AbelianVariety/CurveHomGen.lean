module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.BaseChange

set_option maxSynthPendingDepth 3

/-!
# The generic fibre of an abelian scheme over a domain

For `J` an abelian scheme over `Spec A`, `A` a domain with fraction field `F`, the base change
`J_F` along `Spec F ⟶ Spec A` is an abelian variety over `F`.  The fibre over the generic point is
a base change along `Spec κ(η) ⟶ Spec A`, and `κ(η) ≃ F`; we transport `IsAbelianVariety` along
the isomorphism of bases.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.Descent

/-- `IsAbelianVariety` transports along an isomorphism of base fields and of total spaces. -/
theorem isAbelianVariety_of_iso_base {K K' : Type u} [Field K] [Field K']
    {B : Over (Spec (.of K))} {B' : Over (Spec (.of K'))} [GrpObj B] [GrpObj B']
    (ε : Spec (.of K) ⟶ Spec (.of K')) [IsIso ε] (ψ : B.left ⟶ B'.left) [IsIso ψ]
    (h : B.hom ≫ ε = ψ ≫ B'.hom) [IsAbelianVariety K B] : IsAbelianVariety K' B' := by
  have hw : B'.hom = inv ψ ≫ B.hom ≫ ε := by
    rw [h, IsIso.inv_hom_id_assoc]
  haveI : Nonempty B'.left := ⟨ψ (Classical.arbitrary B.left)⟩
  haveI : IsIntegral B'.left := isIntegral_of_isOpenImmersion (inv ψ)
  have h1 : IsSeparated (inv ψ ≫ B.hom ≫ ε) := inferInstance
  have h2 : LocallyOfFiniteType (inv ψ ≫ B.hom ≫ ε) := inferInstance
  have h3 : QuasiCompact (inv ψ ≫ B.hom ≫ ε) := inferInstance
  have h4 : IsProper (inv ψ ≫ B.hom ≫ ε) := inferInstance
  have h5 : GeometricallyIntegral (inv ψ ≫ B.hom ≫ ε) := by
    rw [GeometricallyIntegral.eq_geometrically,
      MorphismProperty.cancel_left_of_respectsIso (geometrically IsIntegral) (inv ψ),
      MorphismProperty.cancel_right_of_respectsIso (geometrically IsIntegral) B.hom ε,
      ← GeometricallyIntegral.eq_geometrically]
    infer_instance
  rw [← hw] at h1 h2 h3 h4 h5
  haveI : IsVariety K' B'.hom := {}
  haveI : IsProperVariety K' B'.hom := {}
  exact ⟨⟩

/-- Base changes of `J` along `g` and `g'` are isomorphic when `g = ε ≫ g'` for an isomorphism `ε`. -/
theorem exists_iso_pullback {S T T' : Scheme.{u}} (J : Over S) (g : T ⟶ S) (g' : T' ⟶ S)
    (ε : T ⟶ T') [IsIso ε] (h : ε ≫ g' = g) :
    ∃ (ψ : pullback J.hom g ⟶ pullback J.hom g') (_ : IsIso ψ),
      ψ ≫ pullback.snd J.hom g' = pullback.snd J.hom g ≫ ε := by
  have c1 : pullback.fst J.hom g ≫ J.hom = (pullback.snd J.hom g ≫ ε) ≫ g' := by
    rw [Category.assoc, h]; exact pullback.condition
  have c2 : pullback.fst J.hom g' ≫ J.hom = (pullback.snd J.hom g' ≫ inv ε) ≫ g := by
    rw [Category.assoc, ← h, IsIso.inv_hom_id_assoc]; exact pullback.condition
  refine ⟨pullback.lift _ _ c1, ⟨pullback.lift _ _ c2, ?_, ?_⟩, pullback.lift_snd _ _ c1⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

theorem isFractionRing_residueField_of_eq_bot {A : Type u} [CommRing A] [IsDomain A]
    (I : Ideal A) [I.IsPrime] (h : I = ⊥) : IsFractionRing A I.ResidueField := by
  subst h; infer_instance

/-- The residue field of the generic point of `Spec A` is the fraction field. -/
theorem exists_iso_residueField_generic (A : Type u) [CommRing A] [IsDomain A] :
    ∃ (ε : Spec (.of ((Spec (CommRingCat.of A)).residueField (genericPoint (Spec (CommRingCat.of A))))) ⟶
        Spec (CommRingCat.of (FractionRing A))) (_ : IsIso ε),
      ε ≫ Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) =
        (Spec (CommRingCat.of A)).fromSpecResidueField (genericPoint (Spec (CommRingCat.of A))) := by
  set R : CommRingCat := CommRingCat.of A with hR
  set η := genericPoint (Spec R) with hη
  have hbot : η.asIdeal = ⊥ := by
    rw [hη, genericPoint_eq_bot_of_affine R]; rfl
  haveI : η.asIdeal.IsPrime := η.isPrime
  haveI := isFractionRing_residueField_of_eq_bot η.asIdeal hbot
  let f : FractionRing A ≃ₐ[A] η.asIdeal.ResidueField :=
    IsLocalization.algEquiv (nonZeroDivisors A) _ _
  let e : CommRingCat.of (FractionRing A) ≅ (Spec R).residueField η :=
    f.toRingEquiv.toCommRingCatIso ≪≫ (Scheme.Spec.residueFieldIso R η).symm
  refine ⟨Spec.map e.hom, inferInstance, ?_⟩
  rw [← Spec.map_comp, ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField R η, ← Spec.map_comp]
  congr 1
  have h1 : CommRingCat.ofHom (algebraMap A (FractionRing A)) ≫
      f.toRingEquiv.toCommRingCatIso.hom =
      CommRingCat.ofHom (algebraMap R η.asIdeal.ResidueField) := by
    ext a; exact f.commutes a
  simp only [e, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h1]

end KLOS.Descent

end
