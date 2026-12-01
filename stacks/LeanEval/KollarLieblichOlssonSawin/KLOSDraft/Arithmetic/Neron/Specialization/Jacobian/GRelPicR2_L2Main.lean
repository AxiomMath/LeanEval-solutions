module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L2

set_option maxSynthPendingDepth 3

/-!
# L2: `exists_poincareData` from a cover (assembly)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.L2

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec.R2 (exists_spread_picard)
open KLOS.Neron.Spec.R2.L2 (shrink_ring)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- **(L2)** from a cover with section, with the AJ-compatibility of the Poincaré bundle. -/
theorem exists_poincareData_of_cover_compat [CharZero k] (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) [IsDomain (Ab)]
    (G : CurveAJ (baseFibreπ c π (algebraMap (Ab)
      (FractionRing (Ab)))))
    {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
    (g : Ab →+* Ab') (hg : Function.Injective g)
    (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
    (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (E : GenericIso c π G g 𝒥) (cov : CoverData c' π) :
    ∃ P : PoincareData c' π 𝒥, Gen.AJCompat c c' π g hc G 𝒥 E P.PB := by
  obtain ⟨PBK, hcompatK, hgood, hinv⟩ := exists_generic_poincare_compat h c G c' g hg hc 𝒥 E cov
  obtain ⟨hl, hq, hs'⟩ := pR_fp c' 𝒥 cov.B h.smooth h.projective
  haveI := hl; haveI := hq; haveI := hs'
  have hBK : (algebraMap cov.B (BK cov)).comp (algebraMap (Ab') cov.B) =
      algebraMap (Ab') (BK cov) :=
    (IsScalarTower.algebraMap_eq (Ab') cov.B (BK cov)).symm
  obtain ⟨s, hsS, hs⟩ := exists_spread_picard
    (Algebra.algebraMapSubmonoid cov.B (nonZeroDivisors (Ab')))
    (pR c' π 𝒥 cov.B) (pR c' π 𝒥 (BK cov))
    (prodMap c' π 𝒥 (algebraMap cov.B (BK cov)) hBK) (prodMap_isPullback c' π 𝒥 _ hBK) PBK
  obtain ⟨t0, ht0, rfl⟩ := Submonoid.mem_map.1 hsS
  have ht0' : t0 ≠ 0 := nonZeroDivisors.ne_zero ht0
  have hρu : IsUnit (algebraMap cov.B (BK cov) (algebraMap (Ab') cov.B t0)) :=
    IsLocalization.map_units (BK cov) (⟨_, hsS⟩ : Algebra.algebraMapSubmonoid cov.B (nonZeroDivisors (Ab')))
  let ρ : (Localization.Away (algebraMap (Ab') cov.B t0)) →+* BK cov := IsLocalization.Away.lift (algebraMap (Ab') cov.B t0) hρu
  have hρ : ρ.comp (algebraMap cov.B (Localization.Away (algebraMap (Ab') cov.B t0))) = algebraMap cov.B (BK cov) :=
    IsLocalization.Away.lift_comp (algebraMap (Ab') cov.B t0) hρu
  have hBB' : (algebraMap cov.B (Localization.Away (algebraMap (Ab') cov.B t0))).comp (algebraMap (Ab') cov.B) = algebraMap (Ab') (Localization.Away (algebraMap (Ab') cov.B t0)) :=
    (IsScalarTower.algebraMap_eq (Ab') cov.B (Localization.Away (algebraMap (Ab') cov.B t0))).symm
  have hρA : ρ.comp (algebraMap (Ab') (Localization.Away (algebraMap (Ab') cov.B t0))) = algebraMap (Ab') (BK cov) := by
    rw [IsScalarTower.algebraMap_eq (Ab') cov.B (Localization.Away (algebraMap (Ab') cov.B t0)), ← RingHom.comp_assoc, hρ,
      ← IsScalarTower.algebraMap_eq]
  have hcomp : prodMap c' π 𝒥 ρ hρA ≫ prodMap c' π 𝒥 (algebraMap cov.B (Localization.Away (algebraMap (Ab') cov.B t0))) hBB' =
      prodMap c' π 𝒥 (algebraMap cov.B (BK cov)) hBK := by
    rw [prodMap_comp]
    exact prodMap_congr c' π 𝒥 hρ _ _
  obtain ⟨N, hN⟩ := hs ρ hρ (pR c' π 𝒥 (Localization.Away (algebraMap (Ab') cov.B t0))) (prodMap c' π 𝒥 (algebraMap cov.B (Localization.Away (algebraMap (Ab') cov.B t0))) hBB')
    (prodMap_isPullback c' π 𝒥 _ hBB') (prodMap c' π 𝒥 ρ hρA) hcomp
    (prodMap_pR c' π 𝒥 ρ hρA)
  -- the shrunken cover
  obtain ⟨algAway', towerA', hfin, het, hff⟩ := shrink_ring cov.a t0 cov.B
  let cov' : CoverData c' π :=
    { a := cov.a * t0
      ha := mul_ne_zero cov.ha ht0'
      B := (Localization.Away (algebraMap (Ab') cov.B t0))
      commRing := inferInstance
      isDomain := Localization.Away.isDomain (fun h0 => ht0' (cov.algebraMap_injective (h0.trans (map_zero _).symm)))
      alg := inferInstance
      algAway := algAway'
      tower := towerA'
      finite := hfin
      etale := het
      faithfullyFlat := hff
      σ := Spec.map (CommRingCat.ofHom (algebraMap cov.B (Localization.Away (algebraMap (Ab') cov.B t0)))) ≫ cov.σ
      hσ := by
        rw [Category.assoc, cov.hσ, ← Category.assoc, ← Spec.map_comp]
        congr 2 }
  -- factorisation of generic points
  have factor : ∀ {L : Type u} [Field L] (β : (Localization.Away (algebraMap (Ab') cov.B t0)) →+* L),
      Function.Injective (β.comp (algebraMap (Ab') (Localization.Away (algebraMap (Ab') cov.B t0)))) → ∃ βt : BK cov →+* L, βt.comp ρ = β := by
    intro L _ β hinj
    have hunit : ∀ y : Algebra.algebraMapSubmonoid cov.B (nonZeroDivisors (Ab')),
        IsUnit ((β.comp (algebraMap cov.B (Localization.Away (algebraMap (Ab') cov.B t0)))) y) := by
      rintro ⟨y, x, hx, rfl⟩
      refine IsUnit.mk0 _ ?_
      show β (algebraMap cov.B (Localization.Away (algebraMap (Ab') cov.B t0)) (algebraMap (Ab') cov.B x)) ≠ 0
      rw [← IsScalarTower.algebraMap_apply (Ab') cov.B (Localization.Away (algebraMap (Ab') cov.B t0))]
      intro h0
      have := hinj (show β.comp (algebraMap (Ab') (Localization.Away (algebraMap (Ab') cov.B t0))) x = β.comp (algebraMap (Ab') (Localization.Away (algebraMap (Ab') cov.B t0))) 0 by
        simpa using h0)
      exact nonZeroDivisors.ne_zero hx this
    refine ⟨IsLocalization.lift hunit, ?_⟩
    refine IsLocalization.ringHom_ext (Submonoid.powers (algebraMap (Ab') cov.B t0)) ?_
    rw [RingHom.comp_assoc, hρ]
    exact IsLocalization.lift_comp hunit
  obtain ⟨T1, T2⟩ := transfer_generic c' π 𝒥 ρ hρA N PBK hN hgood hinv factor
  exact ⟨⟨cov', N, fun {L} _ β hinj hess => T1 β hinj hess,
    fun {L} _ β β' ψ hβ hβ' hinj hess b => T2 β β' ψ hβ hβ' hinj hess b⟩,
    transfer_compat c c' π g hc G 𝒥 E _ hρA N PBK hN hcompatK factor⟩


/-- **(L2)** from a cover with section (the output of L1). -/
theorem exists_poincareData_of_cover [CharZero k] (h : GSetting k Cb U T cb j π) {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
    (c : Chart (j ≫ cb) Ab) [IsDomain (Ab)]
    (G : CurveAJ (baseFibreπ c π (algebraMap (Ab)
      (FractionRing (Ab)))))
    {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
    (g : Ab →+* Ab') (hg : Function.Injective g)
    (hc : c'.ι = Spec.map (CommRingCat.ofHom g) ≫ c.ι)
    (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (E : GenericIso c π G g 𝒥) (cov : CoverData c' π) :
    Nonempty (PoincareData c' π 𝒥) := by
  obtain ⟨P, -⟩ := exists_poincareData_of_cover_compat h c G c' g hg hc 𝒥 E cov
  exact ⟨P⟩

end KLOS.Neron.Spec.G.R2.L2

end
