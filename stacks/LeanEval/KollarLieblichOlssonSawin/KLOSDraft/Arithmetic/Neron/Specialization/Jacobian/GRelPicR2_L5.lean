module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_Fib
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L5DenseMain
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L5Weil
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologyOfAPoint
public import StacksFrontier.AlgebraicGeometry.Morphisms.SmoothFiberDimensionLocallyConstant
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

set_option maxSynthPendingDepth 3

/-!
# L5 of route R2 (generalised base): vertical compatibility, general form

Only the base-independent part of `RelPicR2_L5` that is used downstream
(`pic_trivial_on_fibres_general` and its external inputs); the `k[X]_f`-specific specialisation
is not needed over a general base `Ab`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules Scheme

open KLOS.Neron.Spec.R2 (RegularFibration IsGenericFieldPoint)

universe u

namespace KLOS.Neron.Spec.G.R2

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
  KLOS.Neron.Spec.R2.Dense.pic_trivial_on_dense_open_aux hp η hη N hN

/-- A line bundle on a regular relative curve with integral fibres over a regular base, trivial
over a nonempty open of the base, is a pullback from the base.  **Proved** in
`RelPicR2_L5Weil.lean` (Stacks 0C5G route: `Pic ↪ Cl` for the normal total space, the divisor of
the trivialising section is a combination of the pulled-back prime divisors `p⁻¹ z`). -/
theorem pic_eq_pullback_of_trivial_on_open (hp : RegularFibration p) (W : S.Opens) (hW : W ≠ ⊥)
    (N : Y.picardGroup) (hN : pullbackPicardHom (Scheme.Opens.ι (p ⁻¹ᵁ W)) N = 0) :
    ∃ M : S.picardGroup, N = pullbackPicardHom p M :=
  KLOS.Neron.Spec.R2.Weil.pic_eq_pullback_of_trivial_on_open hp W hW N hN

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

end KLOS.Neron.Spec.G.R2

end
