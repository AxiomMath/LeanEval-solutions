module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L5Base
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2Defs

set_option maxSynthPendingDepth 3

/-!
# L5 over `Spec R` for a regular domain `R` over `A'`

`fibre_trivial_of_generic_ring`: let `R` be a regular domain with a ring map `A' → R`, and `N` a
line bundle on `T_R = relFibre c π (A' → R)`.  If `N` pulled back along `clsAux` to the generic
point `R → Frac R` is trivial, then it is trivial at every field point `ρ : R → M`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules Scheme

universe u

namespace KLOS.Neron.Spec.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f : k[X]} {p : U ⟶ Spec (CommRingCat.of k)}

/-- `T_M` is the pullback of `T_R` along `Spec M ⟶ Spec R`, with `clsAux` the first projection. -/
theorem isPullback_clsAux (c : Chart p f) (π : T ⟶ U) {R : Type u} [CommRing R]
    [Algebra (Localization.Away f) R] {M : Type u} [Field M] (ρ : R →+* M) :
    IsPullback (clsAux c π ρ)
      (baseFibreπ c π (ρ.comp (algebraMap (Localization.Away f) R)))
      (relπ c π (algebraMap (Localization.Away f) R)) (Spec.map (CommRingCat.ofHom ρ)) := by
  set g : Spec (CommRingCat.of R) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) R)) ≫ c.ι with hg
  have hr : IsPullback (pullback.fst π g) (pullback.snd π g) π g := IsPullback.of_hasPullback π g
  have e : clsAux c π ρ ≫ pullback.fst π g =
      baseFibreι c π (ρ.comp (algebraMap (Localization.Away f) R)) := by
    unfold clsAux; exact pullback.lift_fst _ _ _
  have e2 : Spec.map (CommRingCat.ofHom (ρ.comp (algebraMap (Localization.Away f) R))) ≫ c.ι =
      Spec.map (CommRingCat.ofHom ρ) ≫ g := by
    rw [hg, ← Category.assoc, ← Spec.map_comp]; rfl
  have hbase : IsPullback (baseFibreι c π (ρ.comp (algebraMap (Localization.Away f) R)))
      (baseFibreπ c π (ρ.comp (algebraMap (Localization.Away f) R))) π
      (Spec.map (CommRingCat.ofHom ρ) ≫ g) := by
    rw [← e2]; exact IsPullback.of_hasPullback _ _
  have w : clsAux c π ρ ≫ relπ c π (algebraMap (Localization.Away f) R) =
      baseFibreπ c π (ρ.comp (algebraMap (Localization.Away f) R)) ≫
        Spec.map (CommRingCat.ofHom ρ) := by
    unfold clsAux; exact pullback.lift_snd _ _ _
  rw [← e] at hbase
  exact IsPullback.of_right hbase w hr

theorem pullbackPicardHom_iso_eq_zero_iff {X X' : Scheme.{u}} (e : X ≅ X') (y : X'.picardGroup) :
    pullbackPicardHom e.hom y = 0 ↔ y = 0 := by
  constructor
  · intro h0
    have := congrArg (pullbackPicardHom e.inv) h0
    rw [← pullbackPicardHom_comp_apply, e.inv_hom_id, pullbackPicardHom_id] at this
    rw [map_zero] at this
    simpa using this
  · intro h0; rw [h0, map_zero]

/-- **Generic ⟹ everywhere over `Spec R`** for a regular domain `R` over `A'`. -/
theorem fibre_trivial_of_generic_ring (h : Setting k U T j π) (c : Chart (j ≫ P1.toSpec k) f)
    (R : Type u) [CommRing R] [IsDomain R] [hR : IsRegularRing R]
    [Algebra (Localization.Away f) R]
    (N : (relFibre c π (algebraMap (Localization.Away f) R)).picardGroup)
    (h0 : pullbackPicardHom (clsAux c π (algebraMap R (FractionRing R))) N = 0)
    {M : Type u} [Field M] (ρ : R →+* M) : pullbackPicardHom (clsAux c π ρ) N = 0 := by
  set g : Spec (CommRingCat.of R) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) R)) ≫ c.ι with hg
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of R)) := inferInstance
  have hreg : AlgebraicGeometry.IsRegular (Spec (CommRingCat.of R)) := (isRegular_spec_iff R).2 hR
  have key : ∀ {M' : Type u} [Field M'] (ρ' : R →+* M'),
      pullbackPicardHom (clsAux c π ρ') N = 0 ↔
        pullbackPicardHom (pullback.fst (relπ c π (algebraMap (Localization.Away f) R))
          (Spec.map (CommRingCat.ofHom ρ'))) N = 0 := by
    intro M' _ ρ'
    have hpb := isPullback_clsAux c π ρ'
    have e := hpb.isoPullback_hom_fst
    rw [← e, pullbackPicardHom_comp_apply]
    exact pullbackPicardHom_iso_eq_zero_iff hpb.isoPullback _
  exact (key ρ).2 (pic_trivial_on_fibres_of_baseChange h g hreg N _ (isGenericFieldPoint_fractionRing R)
    ((key _).1 h0) _)

end KLOS.Neron.Spec.R2

end
