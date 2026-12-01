module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueG1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianDegExt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianColim

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# `PoincareCompat` for the colimit datum from a Poincaré bundle `PB`

`PBGood c R M PB` collects the three properties of `PB ∈ Pic (T ×_U 𝒥)` used here:
* `deg`: `b ↦ b^*PB` lands in `Pic⁰` at every field point `ψ : A → L`;
* `aj_cls`: `aj ∘ cls = id` at essentially finite type field points;
* `inj`: `cls` is injective at every generic (injective) field point.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct
  Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2 KLOS.Descent
  KLOS.Descent.Glue KLOS.Descent.Stage KLOS.Descent.Ker KLOS.MordellWeil.Weak.Spreading

universe u

namespace KLOS.Descent.Poincare

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {h : Setting k U T j π} {f : k[X]} {c : Chart (j ≫ P1.toSpec k) f} (R : RelJacobian h c)

/-- `b ↦ b^*PB`. -/
def clsP (PB : (prodScheme c π R.J (Localization.Away f)).picardGroup) {S : Type u} [CommRing S]
    (ψ : Localization.Away f →+* S) (b : PtsAt R.J ψ) : (relFibre c π ψ).picardGroup :=
  pullbackPicardHom (clsMapG (c := c) R.J ψ b) PB

theorem clsMapG_fst' {S : Type u} [CommRing S] (ψ : Localization.Away f →+* S) (b : PtsAt R.J ψ) :
    clsMapG (c := c) R.J ψ b ≫ pullback.fst _ _ =
      fibreMap' c π (RingHom.id (Localization.Away f)) ψ ψ rfl :=
  pullback.lift_fst _ _ _

theorem clsMapG_snd' {S : Type u} [CommRing S] (ψ : Localization.Away f →+* S) (b : PtsAt R.J ψ) :
    clsMapG (c := c) R.J ψ b ≫ pullback.snd (relπ c π (algebraMap (Localization.Away f)
        (Localization.Away f))) (restrictGrpObj (Localization.Away f) R.J).hom =
      relπ c π ψ ≫ ((restrictPts R.J ψ).symm b).left :=
  pullback.lift_snd _ _ _

theorem clsMapG_nat {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Localization.Away f →+* S) (θ : S →+* S') (ψ' : Localization.Away f →+* S')
    (hθ : θ.comp ψ = ψ') (b : PtsAt R.J ψ) :
    fibreMap' c π ψ θ ψ' hθ ≫ clsMapG (c := c) R.J ψ b =
      clsMapG (c := c) R.J ψ' (PtsAt.map R.J θ hθ b) := by
  have e2 : (restrictPts R.J ψ').symm (PtsAt.map R.J θ hθ b) =
      PtsAt.map (restrictGrpObj (Localization.Away f) R.J) θ hθ
        ((restrictPts R.J ψ).symm b) := by
    apply (restrictPts R.J ψ').injective
    rw [MulEquiv.apply_symm_apply, restrictPts_map R.J θ hθ, MulEquiv.apply_symm_apply]
  apply pullback.hom_ext
  · refine ((Category.assoc _ _ _).trans ?_).trans (clsMapG_fst' R ψ' _).symm
    refine (congrArg (fibreMap' c π ψ θ ψ' hθ ≫ ·) (clsMapG_fst' R ψ b)).trans ?_
    subst hθ
    exact fibreMap_comp_fibreMap (c := c) (π := π) (RingHom.id _) ψ θ
  · refine ((Category.assoc _ _ _).trans ?_).trans (clsMapG_snd' R ψ' _).symm
    refine (congrArg (fibreMap' c π ψ θ ψ' hθ ≫ ·) (clsMapG_snd' R ψ b)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (fibreMap'_snd (c := c) (π := π) ψ θ ψ' hθ)).trans ?_
    rw [e2]
    exact Category.assoc _ _ _

theorem clsP_nat (PB : (prodScheme c π R.J (Localization.Away f)).picardGroup)
    {S S' : Type u} [CommRing S] [CommRing S']
    (ψ : Localization.Away f →+* S) (θ : S →+* S') (ψ' : Localization.Away f →+* S')
    (hθ : θ.comp ψ = ψ') (b : PtsAt R.J ψ) :
    pullbackPicardHom (fibreMap' c π ψ θ ψ' hθ) (clsP R PB ψ b) =
      clsP R PB ψ' (PtsAt.map R.J θ hθ b) := by
  refine (pullbackPicardHom_comp_apply _ _ _).symm.trans ?_
  exact congrArg (fun m => pullbackPicardHom m PB) (clsMapG_nat R ψ θ ψ' hθ b)

/-- The three properties of the Poincaré bundle `PB` used for `PoincareCompat`. -/
structure PBGood [IsDomain (Localization.Away f)] (M : ModelAJ c π R.J)
    (PB : (prodScheme c π R.J (Localization.Away f)).picardGroup) : Prop where
  /-- `b ↦ b^*PB` has degree `0` at every field point. -/
  deg : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (b : PtsAt R.J ψ),
    clsP R PB ψ b ∈ picDegZero (relπ c π ψ)
  /-- `aj ∘ cls = id` at essentially finite type field points. -/
  aj_cls : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (hψ : EssFT ψ)
    (b : PtsAt R.J ψ), M.aj ψ hψ (Multiplicative.ofAdd ⟨clsP R PB ψ b, deg ψ b⟩) = b
  /-- `cls` is injective at every generic field point. -/
  inj : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L), Function.Injective ψ →
    Function.Injective (clsP R PB ψ)

theorem clsP_mem_famDegZero [IsDomain (Localization.Away f)] {M : ModelAJ c π R.J}
    {PB : (prodScheme c π R.J (Localization.Away f)).picardGroup} (hPB : PBGood R M PB)
    {S : Type u} [CommRing S] (ψ : Localization.Away f →+* S) (b : PtsAt R.J ψ) :
    clsP R PB ψ b ∈ famDegZero c π ψ := by
  simp only [famDegZero, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]
  intro L _ θ
  have := hPB.deg (θ.comp ψ) (PtsAt.map R.J θ rfl b)
  rw [← clsP_nat R PB ψ θ (θ.comp ψ) rfl b] at this
  exact this

theorem cls_genAJ [IsDomain (Localization.Away f)] {M : ModelAJ c π R.J}
    {PB : (prodScheme c π R.J (Localization.Away f)).picardGroup} (hPB : PBGood R M PB)
    {L : Type u} [Field L] [Algebra k L] [IsDomain (L ⊗[k] Localization.Away f)]
    (hess : EssFT ((algF (f := f) L).comp (inclA f L))) (xs : stageP0 (π := π) c L) :
    clsP R PB ((algF (f := f) L).comp (inclA f L)) (genAJ M hess xs) =
      pullbackPicardHom (fibreMap c π (inclA f L) (algF (f := f) L))
        (pullbackPicardHom (toTL (π := π) c L) (xs : _)) := by
  have h1 := hPB.aj_cls ((algF (f := f) L).comp (inclA f L)) hess (genAJ M hess xs)
  have h2 := M.aj_injective _ hess (h1.trans rfl)
  exact congrArg Subtype.val (Multiplicative.ofAdd.injective h2)

theorem cls_colim_eq [IsDomain (Localization.Away f)] {M : ModelAJ c π R.J}
    {PB : (prodScheme c π R.J (Localization.Away f)).picardGroup} (hPB : PBGood R M PB)
    {L K : Type u} [Field L] [Field K] [Algebra k L] [Algebra k K] [Algebra L K]
    [IsScalarTower k L K] [IsDomain (L ⊗[k] Localization.Away f)]
    [IsDomain (K ⊗[k] Localization.Away f)]
    (hess : EssFT ((algF (f := f) L).comp (inclA f L))) (xs : stageP0 (π := π) c L)
    (y : Sec f R.J K)
    (e : pullbackPicardHom (toTL (π := π) c K)
      (pullbackPicardHom (baseChangeStageMap (j := j) (π := π) L K) (xs : _)) =
        clsP R PB (inclA f K) y) :
    clsP R PB ((algF (f := f) K).comp (inclA f K))
        (PtsAt.map R.J (fracMap (IsScalarTower.toAlgHom k L K))
          (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L K)) (genAJ M hess xs)) =
      clsP R PB ((algF (f := f) K).comp (inclA f K)) (PtsAt.map R.J (algF (f := f) K) rfl y) := by
  have s1 := clsP_nat R PB ((algF (f := f) L).comp (inclA f L)) (fracMap (IsScalarTower.toAlgHom k L K))
    ((algF (f := f) K).comp (inclA f K)) (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L K))
    (genAJ M hess xs)
  have s2 := clsP_nat R PB (inclA f K) (algF (f := f) K) ((algF (f := f) K).comp (inclA f K)) rfl y
  have hid := pic_identity (c := c) (π := π) (L := L) (L' := K) (xs : _)
  have hbf := baseFibreMap_eq_fibreMap' (c := c) (π := π)
    ((algF (f := f) L).comp (inclA f L)) ((algF (f := f) K).comp (inclA f K))
    (fracMap (IsScalarTower.toAlgHom k L K))
    (fracMap_comp_inclA (f := f) (IsScalarTower.toAlgHom k L K))
  refine s1.symm.trans ?_
  refine (congrArg _ (cls_genAJ R hPB hess xs)).trans ?_
  refine (congrArg (fun m => pullbackPicardHom m _) hbf).symm.trans ?_
  refine hid.trans ?_
  exact (congrArg (fun z => pullbackPicardHom (fibreMap c π (inclA f K) (algF (f := f) K)) z) e).trans s2

theorem chartToBase_eq_toTL (K : Type u) [Field K] [Algebra k K] :
    chartToBase c π K = toTL (π := π) c K := rfl

/-- **`PoincareCompat` for the colimit datum**, from a good Poincaré bundle. -/
theorem poincareCompat_aux (hf : f ≠ 0) [IsDomain (Localization.Away f)] (M : ModelAJ c π R.J)
    {PB : (prodScheme c π R.J (Localization.Away f)).picardGroup} (hPB : PBGood R M PB)
    (K : Type u) [Field K] [Algebra k K] (D' : RelJacobianK h c R K)
    (hphi : ∀ (k₁ : IntermediateField k K), k₁.FG →
      ∀ [IsDomain (k₁ ⊗[k] Localization.Away f)], ∃ D₁ : RelJacobianK h c R k₁,
        Glue.PhiCompat R K D' k₁ D₁ ∧ Glue.CanonFor M k₁ D₁)
    (hdz : ∀ x : (baseChangeK (j ≫ P1.toSpec k) π K).picardGroup,
      pullbackPicardHom (toTL (π := π) c K) x ∈ famDegZero c π (inclA f K) → x ∈ D'.P0) :
    RelJacobianK.PoincareCompat R PB D' := by
  haveI := isDomain_tensor (f := f) K hf
  refine ⟨fun y x hxeq => hdz x ?_, fun x y hxeq => ?_⟩
  · have hz := clsP_mem_famDegZero R hPB (inclA f K) y
    have e : pullbackPicardHom (toTL (π := π) c K) x = clsP R PB (inclA f K) y := hxeq
    rw [e]; exact hz
  · obtain ⟨x, hx⟩ := x
    have e : pullbackPicardHom (toTL (π := π) c K) x = clsP R PB (inclA f K) y := hxeq
    have hz := clsP_mem_famDegZero R hPB (inclA f K) y
    obtain ⟨k₁, hk, x₀, rfl⟩ := Colim.stage_pic K h x
    haveI := isDomain_tensor (f := f) (k₁ : Type u) hf
    obtain ⟨D₁, hphi1, hcanon⟩ := hphi k₁ hk
    have h0 := DegExt.stage_degZero h c hf (k₁ : Type u) K x₀ (by rw [e]; exact hz)
    have hx0 : x₀ ∈ D₁.P0 := hcanon.degZero_mem x₀ h0
    obtain ⟨hx', hΦ⟩ := hphi1 ⟨x₀, hx0⟩
    refine hΦ.trans ?_
    haveI := Colim.essFT_of_fg k₁ hk
    obtain ⟨-, -, -, hess0⟩ := stage_ring (L := (k₁ : Type u)) hf
    have hess₁ : EssFT ((algF (f := f) (k₁ : Type u)).comp (inclA f (k₁ : Type u))) :=
      essFT_comp _ _ hess0 (essFT_algebraMap_fractionRing _)
    have hinjK : Function.Injective ((algF (f := f) K).comp (inclA f K)) := by
      refine (IsFractionRing.injective (K ⊗[k] Localization.Away f)
        (FractionRing (K ⊗[k] Localization.Away f))).comp ?_
      exact Algebra.TensorProduct.includeRight_injective (A := K) (B := Localization.Away f)
        (algebraMap k K).injective
    apply stage_section_unique h
    have hsm := secMap_generic h (L := (k₁ : Type u)) (L' := K)
      (D₁.Φ (Multiplicative.ofAdd ⟨x₀, hx0⟩))
    refine hsm.trans ?_
    have hgen := hcanon.generic ⟨x₀, hx0⟩ h0 hess₁
    rw [hgen]
    apply hPB.inj ((algF (f := f) K).comp (inclA f K)) hinjK
    exact cls_colim_eq R hPB hess₁ ⟨x₀, h0⟩ y e

theorem clsFor_eq_clsP (PB : (prodScheme c π R.J (Localization.Away f)).picardGroup)
    {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (y : PtsAt R.J ψ) :
    clsFor c π R.J PB ψ ψ (RingHom.comp_id ψ) y = clsP R PB ψ y := rfl

/-- `PBGood` from the conclusion (H1–H3) of `Export.exists_relJacobian_poincare`. -/
theorem pbGood_of_export [IsDomain (Localization.Away f)] {M : ModelAJ c π R.J}
    {PB : (prodScheme c π R.J (Localization.Away f)).picardGroup}
    (H1 : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (y : PtsAt R.J ψ),
      clsFor c π R.J PB ψ ψ (RingHom.comp_id ψ) y ∈ picDegZero (baseFibreπ c π ψ))
    (H2 : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L) (hψ : EssFT ψ)
        (y : PtsAt R.J ψ) (hmem : clsFor c π R.J PB ψ ψ (RingHom.comp_id ψ) y ∈
          picDegZero (baseFibreπ c π ψ)),
          M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y)
    (H3 : ∀ {L : Type u} [Field L] (ψ : Localization.Away f →+* L), Function.Injective ψ →
        Function.Injective (clsFor c π R.J PB ψ ψ (RingHom.comp_id ψ))) :
    PBGood R M PB :=
  ⟨fun ψ y => H1 ψ y, fun ψ hψ y => H2 ψ hψ y (H1 ψ y), fun ψ hψ => H3 ψ hψ⟩

end KLOS.Descent.Poincare

end
