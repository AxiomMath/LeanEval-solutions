module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L5Base
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs

set_option maxSynthPendingDepth 3

/-!
# L5 over `Spec R` for a regular domain `R` over `A'`

`fibre_trivial_of_generic_ring`: let `R` be a regular domain with a ring map `A' → R`, and `N` a
line bundle on `T_R = relFibre c π (A' → R)`.  If `N` pulled back along `clsAux` to the generic
point `R → Frac R` is trivial, then it is trivial at every field point `ρ : R → M`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules Scheme

open KLOS.Descent.Lnt (GSetting)

open KLOS.Neron.Spec.R2 (IsGenericFieldPoint)

universe u

namespace KLOS.Neron.Spec.G.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab] {p : U ⟶ Spec (CommRingCat.of k)}

/-- `T_M` is the pullback of `T_R` along `Spec M ⟶ Spec R`, with `clsAux` the first projection. -/
theorem isPullback_clsAux (c : Chart p Ab) (π : T ⟶ U) {R : Type u} [CommRing R]
    [Algebra (Ab) R] {M : Type u} [Field M] (ρ : R →+* M) :
    IsPullback (clsAux c π ρ)
      (baseFibreπ c π (ρ.comp (algebraMap (Ab) R)))
      (relπ c π (algebraMap (Ab) R)) (Spec.map (CommRingCat.ofHom ρ)) := by
  set g : Spec (CommRingCat.of R) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap (Ab) R)) ≫ c.ι with hg
  have hr : IsPullback (pullback.fst π g) (pullback.snd π g) π g := IsPullback.of_hasPullback π g
  have e : clsAux c π ρ ≫ pullback.fst π g =
      baseFibreι c π (ρ.comp (algebraMap (Ab) R)) := by
    unfold clsAux; exact pullback.lift_fst _ _ _
  have e2 : Spec.map (CommRingCat.ofHom (ρ.comp (algebraMap (Ab) R))) ≫ c.ι =
      Spec.map (CommRingCat.ofHom ρ) ≫ g := by
    rw [hg, ← Category.assoc, ← Spec.map_comp]; rfl
  have hbase : IsPullback (baseFibreι c π (ρ.comp (algebraMap (Ab) R)))
      (baseFibreπ c π (ρ.comp (algebraMap (Ab) R))) π
      (Spec.map (CommRingCat.ofHom ρ) ≫ g) := by
    rw [← e2]; exact IsPullback.of_hasPullback _ _
  have w : clsAux c π ρ ≫ relπ c π (algebraMap (Ab) R) =
      baseFibreπ c π (ρ.comp (algebraMap (Ab) R)) ≫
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
theorem fibre_trivial_of_generic_ring (h : GSetting k Cb U T cb j π) (c : Chart (j ≫ cb) Ab)
    (R : Type u) [CommRing R] [IsDomain R] [hR : IsRegularRing R]
    [Algebra (Ab) R]
    (N : (relFibre c π (algebraMap (Ab) R)).picardGroup)
    (h0 : pullbackPicardHom (clsAux c π (algebraMap R (FractionRing R))) N = 0)
    {M : Type u} [Field M] (ρ : R →+* M) : pullbackPicardHom (clsAux c π ρ) N = 0 := by
  set g : Spec (CommRingCat.of R) ⟶ U :=
    Spec.map (CommRingCat.ofHom (algebraMap (Ab) R)) ≫ c.ι with hg
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of R)) := inferInstance
  have hreg : AlgebraicGeometry.IsRegular (Spec (CommRingCat.of R)) := (isRegular_spec_iff R).2 hR
  have key : ∀ {M' : Type u} [Field M'] (ρ' : R →+* M'),
      pullbackPicardHom (clsAux c π ρ') N = 0 ↔
        pullbackPicardHom (pullback.fst (relπ c π (algebraMap (Ab) R))
          (Spec.map (CommRingCat.ofHom ρ'))) N = 0 := by
    intro M' _ ρ'
    have hpb := isPullback_clsAux c π ρ'
    have e := hpb.isoPullback_hom_fst
    rw [← e, pullbackPicardHom_comp_apply]
    exact pullbackPicardHom_iso_eq_zero_iff hpb.isoPullback _
  exact (key ρ).2 (pic_trivial_on_fibres_of_baseChange h g hreg N _ (isGenericFieldPoint_fractionRing R)
    ((key _).1 h0) _)

end KLOS.Neron.Spec.G.R2

end
