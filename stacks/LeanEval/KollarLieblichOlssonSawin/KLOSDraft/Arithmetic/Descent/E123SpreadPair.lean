module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadStage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadFields

set_option maxSynthPendingDepth 3

/-!
# `exists_pair_data`: the data for `spread_trace_pair_of_spread_pair` (pieces (2) + (3))

(see `blueprint/B-descent-E123glue.md`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak
  KLOS.MordellWeil.Weak.Spreading

universe u

namespace KLOS.Descent.E123

section Iot

variable {R₀ S K K' : Type u} [CommRing R₀] [CommRing S] [Field K] [Field K']
  [Algebra R₀ S] [Algebra S K'] [Algebra R₀ K] [Algebra K K']
  (𝒜₀ : Over (Spec (CommRingCat.of R₀))) [GrpObj 𝒜₀]
  (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
  (φ : restrictGrpObj K 𝒜₀ ⟶ A) [IsIso φ] [IsMonHom φ]
  (hSK' : (algebraMap S K').comp (algebraMap R₀ S) = (algebraMap K K').comp (algebraMap R₀ K))

/-- `𝒜₀|_S(K') ≅ A(K')`. -/
def iotS : PtsAt (restrictGrpObj S 𝒜₀) (algebraMap S K') ≃* PtsAt A (algebraMap K K') :=
  (restrictPts' 𝒜₀ (algebraMap S K') ((algebraMap K K').comp (algebraMap R₀ K)) hSK').trans
    (modelPts0 𝒜₀ A φ (algebraMap K K'))

theorem iotS_map (ρ : K' →+* K') (hρS : ρ.comp (algebraMap S K') = algebraMap S K')
    (hρK : ρ.comp (algebraMap K K') = algebraMap K K')
    (x : PtsAt (restrictGrpObj S 𝒜₀) (algebraMap S K')) :
    iotS 𝒜₀ A φ hSK' (PtsAt.map (restrictGrpObj S 𝒜₀) ρ hρS x) =
      PtsAt.map A ρ hρK (iotS 𝒜₀ A φ hSK' x) := by
  have hρ₀ : ρ.comp ((algebraMap K K').comp (algebraMap R₀ K)) = (algebraMap K K').comp (algebraMap R₀ K) := by
    rw [← RingHom.comp_assoc, hρK]
  simp only [iotS, MulEquiv.trans_apply]
  rw [restrictPts'_map 𝒜₀ hSK' hSK' ρ hρS hρ₀ x]
  exact modelPts0_map 𝒜₀ A φ (algebraMap K K') ρ (algebraMap K K') hρK _

theorem restrictPts'_symm_cast {T : Type u} [CommRing T] {ψ : S →+* T} {ψ₁ ψ₂ : R₀ →+* T}
    (h₁ : ψ.comp (algebraMap R₀ S) = ψ₁) (h₂ : ψ.comp (algebraMap R₀ S) = ψ₂)
    (z : PtsAt 𝒜₀ ψ₁) :
    restrictPts' 𝒜₀ ψ ψ₂ h₂ ((restrictPts' 𝒜₀ ψ ψ₁ h₁).symm z) =
      PtsAt.map 𝒜₀ (RingHom.id T) (by rw [← h₁, ← h₂]; rfl) z := by
  subst h₁
  subst h₂
  rw [MulEquiv.apply_symm_apply, PtsAt.map_id]

end Iot

section PtsBC

variable {K : Type u} [Field K] (K' : Type u) [Field K'] [Algebra K K']
  (A : Over (Spec (CommRingCat.of K))) [GrpObj A]

theorem liftPt_eq_pullLift (a : constPts A K') :
    liftPt (k := K) (A := K') (A' := K') (X := A) a =
      pullLift (algebraMap K K') A (RingHom.id K') (RingHom.comp_id _) a := by
  apply Over.OverMorphism.ext
  refine pullback.hom_ext ?_ ?_
  · erw [liftPt_left_fst]; exact (pullback.lift_fst _ _ _).symm
  · erw [liftPt_left_snd]; exact (pullback.lift_snd _ _ _).symm

theorem ptsBaseChange_eq (c : PtsAt (BbcG (algebraMap K K') A) (RingHom.id K')) :
    ptsBaseChange K' A (Additive.ofMul c) =
      Additive.ofMul (pullProj (algebraMap K K') A (RingHom.id K') (RingHom.comp_id _) c) := by
  apply (ptsBaseChange K' A).symm.injective
  rw [AddEquiv.symm_apply_apply]
  show Additive.ofMul c = Additive.ofMul (liftPt (k := K) (A := K') (A' := K') (X := A)
    (pullProj (algebraMap K K') A (RingHom.id K') (RingHom.comp_id _) c))
  refine congrArg Additive.ofMul ?_
  exact ((liftPt_eq_pullLift K' A _).trans (pullLift_pullProj _ _ _ _ _)).symm

end PtsBC


section TrF

variable {Fb K K' : Type u} [Field Fb] [Field K] [Field K'] [Algebra Fb K'] [Algebra K K']
  (B' : Over (Spec (CommRingCat.of Fb))) [GrpObj B']
  (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
  (τ' : (baseChangeFun Fb K').obj B' ⟶ (baseChangeFun K K').obj A) [IsMonHom τ']

theorem ptsBaseChange_trF (τ'' : BbcG (algebraMap Fb K') B' ⟶ BbcG (algebraMap K K') A)
    (hτ : τ'' = τ') (b : Pts B' Fb) :
    ptsBaseChange K' A (trF τ' b) =
      Additive.ofMul (pullProj (algebraMap K K') A (RingHom.id K') (RingHom.comp_id _)
        (pullLift (algebraMap Fb K') B' (RingHom.id K') (RingHom.comp_id _)
          (Additive.toMul (Pts.map (Algebra.ofId Fb K') b) : PtsAt B' (algebraMap Fb K')) ≫
            τ'')) := by
  have h1 : trF τ' b = Additive.ofMul
      (liftPt (k := Fb) (A := K') (A' := K') (X := B')
        (Additive.toMul (Pts.map (Algebra.ofId Fb K') b)) ≫ τ'') := by
    rw [hτ]; rfl
  rw [h1]
  exact (ptsBaseChange_eq K' A _).trans (by rw [liftPt_eq_pullLift]; rfl)

end TrF

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- **Pieces (2) + (3).**  Data for `spread_trace_pair_of_spread_pair`: a finitely generated
`F`-algebra `R` with `Frac R = K`... (only `R → K`, `R → K'` towers are needed), an `R`-group scheme
`𝒜` (the base change of a model to `R = R₀[1/g]`), the point isomorphism `iot` with `A(K')`
(equivariant), and a point-level pair `P'` over `R` which restricts to `trF τ'` on `K'`-points. -/
theorem exists_pair_data [CharZero F] [Algebra.EssFiniteType F K] (Fb K' : Type u) [Field Fb]
    [Field K'] [Algebra F Fb] [IsAlgClosure F Fb] [Algebra K K'] [Algebra F K'] [Algebra Fb K']
    [IsScalarTower F K K'] [IsScalarTower F Fb K'] [CharZero K'] (hK' : IsKbar F K Fb K')
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety K A]
    (B' : Over (Spec (CommRingCat.of Fb))) [GrpObj B'] [IsCommMonObj B'] [IsAbelianVariety Fb B']
    (τ' : (baseChangeFun Fb K').obj B' ⟶ (baseChangeFun K K').obj A) [IsMonHom τ'] :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra F R) (_ : Algebra R K) (_ : Algebra R K')
      (_ : IsScalarTower R K K') (_ : IsScalarTower F R K') (_ : Algebra.FiniteType F R)
      (𝒜 : Over (Spec (CommRingCat.of R))) (_ : GrpObj 𝒜) (_ : LocallyOfFinitePresentation 𝒜.hom)
      (iot : Additive (PtsAt 𝒜 (algebraMap R K')) ≃+ Pts A K')
      (_ : ∀ (σ' : K' ≃ₐ[K] K') (x : PtsAt 𝒜 (algebraMap R K')),
        iot (Additive.ofMul (PtsAt.map 𝒜 σ'.toRingHom (by ext r; simp only [RingHom.comp_apply, AlgEquiv.toRingEquiv_toRingHom]; rw [IsScalarTower.algebraMap_apply R K K']; exact σ'.commutes _) x)) =
          Pts.map σ'.toAlgHom (iot (Additive.ofMul x)))
      (P' : PtsPairData F R 𝒜 Fb B'),
      ∀ b : Pts B' Fb,
        iot (Additive.ofMul (P'.τ (algebraMap Fb K') (algebraMap R K')
          (by rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq])
          (Additive.toMul (Pts.map (Algebra.ofId Fb K') b) : PtsAt B' (algebraMap Fb K'))))
          = ptsBaseChange K' A (trF τ' b) :=
  by
  classical
  haveI : Algebra.IsAlgebraic F Fb := IsAlgClosure.isAlgebraic
  obtain ⟨R0, _, _, _, _, _, _, _, 𝒜0, _, _, hab, φ, hiso, hmon⟩ := exists_model F K A
  letI : Algebra R0 K' := ((algebraMap K K').comp (algebraMap R0 K)).toAlgebra
  haveI : IsScalarTower R0 K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower F R0 K' := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply F K K', IsScalarTower.algebraMap_apply F R0 K,
      IsScalarTower.algebraMap_apply R0 K K']
  letI : Algebra (Fb ⊗[F] R0) K' := (tensToK' F Fb K' R0).toAlgebra
  have hΛ : algebraMap (Fb ⊗[F] R0) K' = tensToK' F Fb K' R0 := rfl
  let incL := Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R0)
  let incR := (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R0)).toRingHom
  have hL : (algebraMap (Fb ⊗[F] R0) K').comp incL = algebraMap Fb K' :=
    RingHom.ext fun b => by simp [hΛ, tensToK', incL]
  have hR : (algebraMap (Fb ⊗[F] R0) K').comp incR =
      (algebraMap K K').comp (algebraMap R0 K) :=
    RingHom.ext fun r => by
      simp [hΛ, tensToK', incR, ← IsScalarTower.algebraMap_apply R0 K K']
  let φ' : restrictGrpObj K 𝒜0 ⟶ A := φ
  haveI : IsIso φ' := hiso
  haveI : IsMonHom φ' := hmon
  let τ'' : BbcG (algebraMap Fb K') B' ⟶ BbcG (algebraMap K K') A := τ'
  haveI : IsMonHom τ'' := ‹IsMonHom τ'›
  have hB : FinitePresentation B'.hom := ⟨inferInstance, inferInstance, inferInstance⟩
  have hX : FinitePresentation (BbcG incL B').hom := KLOS.E1.fp_pullback _ hB
  have hA : FinitePresentation 𝒜0.hom := ⟨inferInstance, inferInstance, inferInstance⟩
  have hY : FinitePresentation (BbcG incR 𝒜0).hom := KLOS.E1.fp_pullback _ hA
  obtain ⟨i, τs, hτnat, hτK⟩ := exists_spread_pts_hom (Λ := Fb ⊗[F] R0) (K' := K')
    (BbcG incL B') (BbcG incR 𝒜0) hX hY
    (fun {T} _ θ => genFam B' A 𝒜0 τ'' φ' incL incR (algebraMap (Fb ⊗[F] R0) K') hL hR θ)
    (fun {T T'} _ _ θ ρ θ' h x =>
      genFam_nat B' A 𝒜0 τ'' φ' incL incR (algebraMap (Fb ⊗[F] R0) K') hL hR θ ρ θ' h x)
  obtain ⟨g, hg, H⟩ := exists_stage_localization hK' R0 hΛ i
  have hgK : IsUnit (algebraMap R0 K g) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective R0 K)).2 hg)
  letI : Algebra (Localization.Away g) K := (IsLocalization.Away.lift g hgK).toAlgebra
  haveI : IsScalarTower R0 (Localization.Away g) K :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.lift]
  letI : Algebra (Localization.Away g) K' :=
    ((algebraMap K K').comp (algebraMap (Localization.Away g) K)).toAlgebra
  haveI : IsScalarTower (Localization.Away g) K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R0 (Localization.Away g) K' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply R0 K K', IsScalarTower.algebraMap_apply R0 (Localization.Away g) K,
        ← IsScalarTower.algebraMap_apply (Localization.Away g) K K']
  haveI : IsScalarTower F (Localization.Away g) K' :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply F R0 (Localization.Away g) x,
        ← IsScalarTower.algebraMap_apply R0 (Localization.Away g) K',
        ← IsScalarTower.algebraMap_apply F R0 K']
  obtain ⟨κ, hκa, hκK⟩ := H (Localization.Away g)
  have hSK' : (algebraMap (Localization.Away g) K').comp (algebraMap R0 (Localization.Away g)) =
      (algebraMap K K').comp (algebraMap R0 K) := by
    ext r
    exact (IsScalarTower.algebraMap_apply R0 (Localization.Away g) K' r).symm.trans
      (IsScalarTower.algebraMap_apply R0 K K' r)
  let P' := pairOfStage (F := F) (Fb := Fb) (R₀ := R0) (S := Localization.Away g) B' 𝒜0
    (algebraMap (Fb ⊗[F] R0) (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K'))) κ hκa
    (fun {T} _ ω => τs ω) hτnat
  refine ⟨Localization.Away g, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, restrictGrpObj (Localization.Away g) 𝒜0,
    inferInstance, ?_, MulEquiv.toAdditive (iotS 𝒜0 A φ' hSK'), ?_, P', ?_⟩
  · exact inferInstanceAs (LocallyOfFinitePresentation (pullback.snd _ _))
  · intro σ' x
    exact congrArg Additive.ofMul (iotS_map 𝒜0 A φ' hSK' σ'.toRingHom
      (by ext r; simp only [RingHom.comp_apply, AlgEquiv.toRingEquiv_toRingHom]; rw [IsScalarTower.algebraMap_apply (Localization.Away g) K K']; exact σ'.commutes _)
      (RingHom.ext fun r => σ'.commutes r) x)
  · intro b
    have hh : (algebraMap Fb K').comp (algebraMap F Fb) =
        (algebraMap (Localization.Away g) K').comp (algebraMap F (Localization.Away g)) := by
      rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
    have hTL : tensLift F Fb (Localization.Away g) (algebraMap Fb K')
        (algebraMap (Localization.Away g) K') hh = tensToK' F Fb K' (Localization.Away g) :=
      (tensLift_unique F Fb (Localization.Away g) _ _ hh _
        (by ext b; simp [tensToK']) (by ext r; simp [tensToK'])).symm
    have hωeq : (tensLift F Fb (Localization.Away g) (algebraMap Fb K')
        (algebraMap (Localization.Away g) K') hh).comp κ =
        (RingHom.id K').comp (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')).val.toRingHom := by
      rw [hTL, hκK]; rfl
    rw [ptsBaseChange_trF B' A τ' τ'' rfl b]
    refine congrArg Additive.ofMul ?_
    set x : PtsAt B' (algebraMap Fb K') := Additive.toMul (Pts.map (Algebra.ofId Fb K') b) with hx
    change iotS 𝒜0 A φ' hSK' ((restrictPts' 𝒜0 (algebraMap (Localization.Away g) K')
      ((algebraMap (Localization.Away g) K').comp (algebraMap R0 (Localization.Away g))) rfl).symm
        (stageEv B' 𝒜0 (algebraMap (Fb ⊗[F] R0) (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')))
          (fun {T} _ ω => τs ω) ((tensLift F Fb (Localization.Away g) (algebraMap Fb K')
            (algebraMap (Localization.Away g) K') hh).comp κ) _ _ x)) = _
    have hL₂ : ((((RingHom.id K').comp (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')).val.toRingHom).comp
        (algebraMap (Fb ⊗[F] R0) (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')))).comp
        (Algebra.TensorProduct.includeLeftRingHom (R := F) (A := Fb) (B := R0))) = algebraMap Fb K' := by
      rw [← hωeq]; exact stage_left _ κ hκa _ _ hh
    have hR₂ : ((((RingHom.id K').comp (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')).val.toRingHom).comp
        (algebraMap (Fb ⊗[F] R0) (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')))).comp
        (Algebra.TensorProduct.includeRight (R := F) (A := Fb) (B := R0)).toRingHom) =
        (algebraMap (Localization.Away g) K').comp (algebraMap R0 (Localization.Away g)) := by
      rw [← hωeq]; exact stage_right _ κ hκa _ _ hh
    rw [stageEv_congr B' 𝒜0 (algebraMap (Fb ⊗[F] R0) (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')))
      (fun {T} _ ω => τs ω) _ ((RingHom.id K').comp (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')).val.toRingHom)
      hωeq _ _ hL₂ hR₂ x]
    simp only [stageEv, MonoidHom.mk'_apply]
    erw [hτK (RingHom.id K')]
    simp only [genFam, MonoidHom.mk'_apply]
    have E1 : pullProj incL B' ((RingHom.id K').comp (algebraMap (Fb ⊗[F] R0) K'))
        (by rw [RingHom.comp_assoc, hL]; rfl)
        (pullLift incL B' (((RingHom.id K').comp (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')).val.toRingHom).comp
          (algebraMap (Fb ⊗[F] R0) (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')))) hL₂ x) = x :=
      pullProj_pullLift incL B' _ hL₂ x
    rw [E1]
    have E2 : ∀ q : PtsAt 𝒜0 (((RingHom.id K').comp (algebraMap K K')).comp (algebraMap R0 K)),
        pullProj incR 𝒜0 (((RingHom.id K').comp (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')).val.toRingHom).comp
          (algebraMap (Fb ⊗[F] R0) (Algebra.adjoin (Fb ⊗[F] R0) (i : Set K')))) hR₂
          (pullLift incR 𝒜0 ((RingHom.id K').comp (algebraMap (Fb ⊗[F] R0) K'))
            (by rw [RingHom.comp_assoc, hR, ← RingHom.comp_assoc]) q) =
        PtsAt.map 𝒜0 (RingHom.id K') (by rw [RingHom.id_comp]; exact hSK'.symm.trans (by rfl)) q := by
      intro q
      exact pullProj_pullLift_cast incR ((RingHom.id K').comp (algebraMap (Fb ⊗[F] R0) K'))
        (by rw [RingHom.comp_assoc, hR, ← RingHom.comp_assoc]) hR₂ q
    rw [E2]
    simp only [iotS, MulEquiv.trans_apply]
    rw [restrictPts'_symm_cast 𝒜0 rfl hSK']
    have E4 : ∀ (W : PtsAt A (algebraMap K K')) {θmid : R0 →+* K'}
        (h1 : (RingHom.id K').comp θmid = (algebraMap K K').comp (algebraMap R0 K))
        (h2 : (RingHom.id K').comp ((algebraMap K K').comp (algebraMap R0 K)) = θmid),
        modelPts0 𝒜0 A φ' (algebraMap K K') (PtsAt.map 𝒜0 (RingHom.id K') h1
          (PtsAt.map 𝒜0 (RingHom.id K') h2
            ((modelPts0 𝒜0 A φ' (algebraMap K K')).symm W))) = W := by
      intro W θmid h1 h2
      rw [PtsAt.map_map, PtsAt.map_congr 𝒜0 (RingHom.id_comp (RingHom.id K')) _ (RingHom.id_comp _),
        PtsAt.map_id, MulEquiv.apply_symm_apply]
    exact E4 _ _ _

end KLOS.Descent.E123
