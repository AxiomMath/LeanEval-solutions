module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PiecesDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_Fib
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L5DenseMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L5Weil
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologyOfAPoint
public import StacksFrontier.AlgebraicGeometry.Morphisms.SmoothFiberDimensionLocallyConstant
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

set_option maxSynthPendingDepth 3

/-!
# L5 of route R2: vertical compatibility (`pic_trivial_on_fibres`)

**General form.**  Let `p : Y ⟶ S` be a smooth relative curve over a regular integral Noetherian
scheme `S` with integral fibres (`RegularFibration p`).  A line bundle `N` on `Y` that is trivial
on the generic fibre is trivial on **every** fibre `Y_ψ` (`ψ : Spec L ⟶ S`, `L` a field)
(`pic_trivial_on_fibres_general`).  The specialization to `S = Spec k[X]_f` is
`pic_trivial_on_fibres_of_setting`, from which `RelPicR2.pic_trivial_on_fibres` follows.

Proof, from two EXTERNAL statements about `Pic(Y)`:

1. (`pic_trivial_on_dense_open`, EGA IV 8.5.2 / 8.8.2) `N` trivial on the generic fibre
   `⇒` `N` trivial on `p⁻¹ W` for a dense open `W ⊆ S` (the generic fibre is the limit of the
   `p⁻¹ W`, and `Y` is of finite presentation over `S`).
2. (`pic_eq_pullback_of_trivial_on_open`) `N` trivial on `p⁻¹ W`, `Y` regular (hence normal,
   so `Pic Y ↪ Cl Y`, Stacks 0BE8) `⇒` the Weil divisor `div(s)` of the trivialising section is
   supported on prime divisors of `Y` lying over points of `S ∖ W`; each such prime divisor is
   `p⁻¹ Z` for a prime divisor `Z` of `S` (flatness gives `codim` going-down; the fibre over the
   generic point of `Z` is integral), so `div(s) = p^* D_S`; `S` is locally factorial
   (regular), so `D_S` is Cartier and `N ≅ p^* 𝒪_S(D_S)` (Stacks 0BE9, 0BE8).

Then `N = p^* M` and the restriction of `p^* M` to `Y_ψ` factors through `Pic(Spec L) = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules Scheme

universe u

namespace KLOS.Neron.Spec.R2

section External

variable {Y S : Scheme.{u}} {p : Y ⟶ S}

/-- **(EXTERNAL, EGA IV 8.5.2)** A line bundle trivial on the generic fibre is trivial over a
dense open of the base.

Plan: reduce to `S = Spec R` affine (`Y₀ = p⁻¹ S₀` is qcqs, `p` qc and qs).  The generic fibre
`Y_η = lim_g p⁻¹ D(g)` is a cofiltered limit of qcqs schemes with affine transition maps, and a
line bundle is a finitely presented module, so an isomorphism `𝒪 ≅ N` over the limit descends to
a stage: `AlgebraicGeometry.exists_stage_isIso_pullback_map` (Tag 01ZR,
`StacksDraft/AlgebraicGeometry/Limits/EventualModuleIsoSection.lean`).  Missing: the diagram and
limit cone `Y_η = lim_g p⁻¹ D(g)` and the bridge `IsInvertible → finitely presented`. -/
theorem pic_trivial_on_dense_open (hp : RegularFibration p) {K : Type u} [Field K]
    (η : Spec (CommRingCat.of K) ⟶ S) (hη : haveI := hp.isIntegral; IsGenericFieldPoint η)
    (N : Y.picardGroup) (hN : pullbackPicardHom (pullback.fst p η) N = 0) :
    ∃ W : S.Opens, W ≠ ⊥ ∧ pullbackPicardHom (Scheme.Opens.ι (p ⁻¹ᵁ W)) N = 0 :=
  Dense.pic_trivial_on_dense_open_aux hp η hη N hN

/-- A line bundle on a regular relative curve with integral fibres over a regular base, trivial
over a nonempty open of the base, is a pullback from the base.  **Proved** in
`RelPicR2_L5Weil.lean` (Stacks 0C5G route: `Pic ↪ Cl` for the normal total space, the divisor of
the trivialising section is a combination of the pulled-back prime divisors `p⁻¹ z`). -/
theorem pic_eq_pullback_of_trivial_on_open (hp : RegularFibration p) (W : S.Opens) (hW : W ≠ ⊥)
    (N : Y.picardGroup) (hN : pullbackPicardHom (Scheme.Opens.ι (p ⁻¹ᵁ W)) N = 0) :
    ∃ M : S.picardGroup, N = pullbackPicardHom p M :=
  Weil.pic_eq_pullback_of_trivial_on_open hp W hW N hN

end External

/-- **Vertical compatibility, general form.** -/
theorem pic_trivial_on_fibres_general {Y S : Scheme.{u}} {p : Y ⟶ S} (hp : RegularFibration p)
    {K : Type u} [Field K] (η : Spec (CommRingCat.of K) ⟶ S)
    (hη : haveI := hp.isIntegral; IsGenericFieldPoint η)
    (N : Y.picardGroup) (hN : pullbackPicardHom (pullback.fst p η) N = 0)
    {L : Type u} [Field L] (ψ : Spec (CommRingCat.of L) ⟶ S) :
    pullbackPicardHom (pullback.fst p ψ) N = 0 := by
  obtain ⟨W, hW, hNW⟩ := pic_trivial_on_dense_open hp η hη N hN
  obtain ⟨M, rfl⟩ := pic_eq_pullback_of_trivial_on_open hp W hW N hNW
  rw [← pullbackPicardHom_comp_apply, pullback.condition, pullbackPicardHom_comp_apply]
  haveI := subsingleton_picardGroup_spec_field L
  rw [Subsingleton.elim (pullbackPicardHom ψ M) 0, map_zero]

section Setting

open Polynomial

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}


theorem exists_iso_residueField_bot (A : Type u) [CommRing A] [IsDomain A] (x : Spec (CommRingCat.of A)) (h : x.asIdeal = ⊥) :
    ∃ e : Spec (CommRingCat.of (FractionRing A)) ≅ Spec ((Spec (CommRingCat.of A)).residueField x),
      Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A))) =
        e.hom ≫ (Spec (CommRingCat.of A)).fromSpecResidueField x := by
  obtain ⟨I, hI⟩ := x
  simp only at h
  subst h
  let ε : FractionRing A ≃ₐ[A] (⊥ : Ideal A).ResidueField :=
    IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) _
  let φ : (Spec (CommRingCat.of A)).residueField ⟨⊥, hI⟩ ≅ CommRingCat.of (FractionRing A) :=
    (Spec.residueFieldIso (CommRingCat.of A) ⟨⊥, hI⟩) ≪≫ ε.symm.toRingEquiv.toCommRingCatIso
  refine ⟨⟨Spec.map φ.hom, Spec.map φ.inv, by rw [← Spec.map_comp]; simp, by rw [← Spec.map_comp]; simp⟩, ?_⟩
  have key := Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of A) ⟨⊥, hI⟩
  show _ = Spec.map φ.hom ≫ _
  erw [← key]
  simp only [← Spec.map_comp]
  congr 1
  ext a
  simp [φ, ε]

/-- The generic point of `Spec A` for a domain `A`, with its residue field `Frac A`. -/
theorem isGenericFieldPoint_fractionRing (A : Type u) [CommRing A] [IsDomain A] :
    IsGenericFieldPoint (S := Spec (CommRingCat.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))) := by
  have h : (genericPoint (Spec (CommRingCat.of A))).asIdeal = ⊥ :=
    congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (CommRingCat.of A))
  exact exists_iso_residueField_bot A _ h

theorem isRegularRing_of_isLocalization (R : Type u) [CommRing R] [IsRegularRing R]
    (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsRegularRing S := by
  haveI : IsNoetherianRing S := IsLocalization.isNoetherianRing M S inferInstance
  refine ⟨fun q hq => ?_⟩
  let p := q.comap (algebraMap R S)
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  haveI := IsRegularRing.isRegularLocalRing_localization p
  haveI : IsScalarTower R S (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalization.AtPrime (Localization.AtPrime q) p :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M (Localization.AtPrime q) q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (Localization.AtPrime q)).toRingEquiv

/-- In the Néron setting, `T_{A'} = T ×_U Spec k[X]_{f'} ⟶ Spec k[X]_{f'}` is a
smooth relative curve over a regular integral Noetherian scheme with integral fibres. -/
theorem regularFibration_of_setting (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0)
    (c : Chart (j ≫ P1.toSpec k) f) : RegularFibration (pullback.snd π c.ι) := by
  haveI := isDomain_away hf
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : SmoothOfRelativeDimension 1 (pullback.snd π c.ι) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback π c.ι) h.smooth
  haveI : IsRegularRing (Localization.Away f) :=
    isRegularRing_of_isLocalization k[X] (Submonoid.powers f) _
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : GeometricallyConnected (pullback.snd π c.ι) := by
    refine ⟨fun K _ y Z fst snd hpb => ?_⟩
    have hpb' : IsPullback (fst ≫ pullback.fst π c.ι) snd π (y ≫ c.ι) :=
      IsPullback.paste_horiz hpb (IsPullback.of_hasPullback π c.ι)
    haveI := h.connected K (y ≫ c.ι)
    exact (Scheme.homeoOfIso hpb'.isoPullback).symm.surjective.connectedSpace
      (Scheme.homeoOfIso hpb'.isoPullback).symm.continuous
  exact ⟨inferInstance, inferInstance, inferInstance,
    isRegular_of_smooth_over_regular (𝟙 (Spec (CommRingCat.of (Localization.Away f)))),
    inferInstance, inferInstance, inferInstance, fun s => isIntegral_fiber_of_smooth_of_geometricallyConnected _ s⟩

/-- The comparison `T_ψ ⟶ Y ×_S Spec L` for `Y = T_{A'}`. -/
def fibreToPullback {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f) (π : T ⟶ U) {L : Type u}
    [Field L] (ψ : Localization.Away f →+* L) :
    baseFibre c π ψ ⟶ pullback (pullback.snd π c.ι) (Spec.map (CommRingCat.ofHom ψ)) :=
  pullback.lift
    (pullback.lift (baseFibreι c π ψ) (baseFibreπ c π ψ ≫ Spec.map (CommRingCat.ofHom ψ))
      (by rw [Category.assoc]; exact pullback.condition))
    (baseFibreπ c π ψ) (pullback.lift_snd _ _ _)

theorem fibreToPullback_comp {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f) (π : T ⟶ U) {L : Type u}
    [Field L] (ψ : Localization.Away f →+* L) :
    fibreToPullback c π ψ ≫ pullback.fst _ _ ≫ pullback.fst π c.ι = baseFibreι c π ψ := by
  rw [fibreToPullback, pullback.lift_fst_assoc, pullback.lift_fst]

/-- The comparison `Y ×_S Spec L ⟶ T_ψ`. -/
def pullbackToFibre {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f) (π : T ⟶ U) {L : Type u}
    [Field L] (ψ : Localization.Away f →+* L) :
    pullback (pullback.snd π c.ι) (Spec.map (CommRingCat.ofHom ψ)) ⟶ baseFibre c π ψ :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst π c.ι) (pullback.snd _ _) (by
    have h1 := pullback.condition (f := π) (g := c.ι)
    have h2 := pullback.condition (f := pullback.snd π c.ι)
      (g := Spec.map (CommRingCat.ofHom ψ))
    simp only [Category.assoc, h1]
    rw [← Category.assoc, h2]; simp)

theorem pullbackToFibre_comp {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f) (π : T ⟶ U) {L : Type u}
    [Field L] (ψ : Localization.Away f →+* L) :
    pullbackToFibre c π ψ ≫ baseFibreι c π ψ =
      pullback.fst (pullback.snd π c.ι) (Spec.map (CommRingCat.ofHom ψ)) ≫ pullback.fst π c.ι := by
  unfold pullbackToFibre baseFibreι
  exact pullback.lift_fst _ _ _

theorem pic_baseFibre_eq {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f) (π : T ⟶ U) {L : Type u}
    [Field L] (ψ : Localization.Away f →+* L) (x : T.picardGroup) :
    pullbackPicardHom (baseFibreι c π ψ) x =
      pullbackPicardHom (fibreToPullback c π ψ)
        (pullbackPicardHom (pullback.fst (pullback.snd π c.ι) (Spec.map (CommRingCat.ofHom ψ)))
          (pullbackPicardHom (pullback.fst π c.ι) x)) := by
  have := congrArg (fun φ => pullbackPicardHom φ x) (fibreToPullback_comp c π ψ)
  simp only [pullbackPicardHom_comp_apply] at this
  exact this.symm

theorem pic_pullback_eq {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f) (π : T ⟶ U) {L : Type u}
    [Field L] (ψ : Localization.Away f →+* L) (x : T.picardGroup) :
    pullbackPicardHom (pullback.fst (pullback.snd π c.ι) (Spec.map (CommRingCat.ofHom ψ)))
        (pullbackPicardHom (pullback.fst π c.ι) x) =
      pullbackPicardHom (pullbackToFibre c π ψ) (pullbackPicardHom (baseFibreι c π ψ) x) := by
  have := congrArg (fun φ => pullbackPicardHom φ x) (pullbackToFibre_comp c π ψ)
  simp only [pullbackPicardHom_comp_apply] at this
  exact this.symm

/-- **Vertical compatibility** (L5): a class of `Pic T` trivial on the generic fibre of
`T_{A'} → Spec A'` is trivial on every fibre. -/
theorem pic_trivial_on_fibres_of_setting (h : Setting k U T j π) {f : k[X]} (hf : f ≠ 0)
    (c : Chart (j ≫ P1.toSpec k) f) (x : T.picardGroup)
    (hx : haveI := isDomain_away hf
      pullbackPicardHom (baseFibreι c π (algebraMap (Localization.Away f)
        (FractionRing (Localization.Away f)))) x = 0)
    {L : Type u} [Field L] (ψ : Localization.Away f →+* L) :
    pullbackPicardHom (baseFibreι c π ψ) x = 0 := by
  haveI := isDomain_away hf
  have hp := regularFibration_of_setting h hf c
  rw [pic_baseFibre_eq]
  rw [pic_trivial_on_fibres_general hp _ (isGenericFieldPoint_fractionRing _)
    (pullbackPicardHom (pullback.fst π c.ι) x) ?_ (Spec.map (CommRingCat.ofHom ψ))]
  · exact map_zero _
  · refine (pic_pullback_eq c π (algebraMap (Localization.Away f)
      (FractionRing (Localization.Away f))) x).trans ?_
    have h0 : pullbackPicardHom (baseFibreι c π (algebraMap (Localization.Away f)
        (FractionRing (Localization.Away f)))) x = 0 := hx
    exact (congrArg (fun y => pullbackPicardHom _ y) h0).trans (map_zero _)

end Setting

end KLOS.Neron.Spec.R2

end
