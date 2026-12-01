module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportAdd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportH12
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportH3
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.LangNeronCurveDescentCover

set_option maxSynthPendingDepth 3

/-!
# Assembly of a good rigidified Poincaré bundle from Poincaré data on a cover

Generalised-base analogue of `Export.exists_relJacobian_poincare`: given `PoincareData P` on a
cover and a descent `PB₁` of the (normalised) cover bundle to the base, the normalisation of `PB₁` is
rigidified and satisfies (H1) degree `0`, (H2) `aj ∘ cls = id` and (H3) `cls` injective.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules KLOS.MordellWeil.Weak.Spreading KLOS.Neron.Spec
  KLOS.Neron.Spec.G.R2

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.Export

open KLOS.Neron.Spec.G.R2.L4Aux (prodMap jacMap)

section Normalise

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (J : Over (Spec (CommRingCat.of Ab'))) [GrpObj J]
  (σ' : Spec (CommRingCat.of Ab') ⟶ T) (hσ' : σ' ≫ π = c'.ι)

/-- `normalise` does not change the classifying map `cls` at a field point. -/
theorem cls_normalise {R : Type u} [CommRing R] [Algebra Ab' R] (PB : (prodScheme c' π J R).picardGroup)
    {L : Type u} [Field L] (β : R →+* L) (b : PtsAt J (β.comp (algebraMap Ab' R))) :
    cls c' π J (normalise c' J σ' hσ' R PB) β b = cls c' π J PB β b := by
  unfold normalise cls
  rw [map_sub, ← pullbackPicardHom_comp_apply]
  have e : clsMap c' π J β b ≫ projJR c' (π := π) J R =
      baseFibreπ c' π (β.comp (algebraMap Ab' R)) ≫ ((restrictPts J β).symm b).left :=
    pullback.lift_snd _ _ _
  rw [e, pullbackPicardHom_comp_apply]
  haveI := subsingleton_picardGroup_spec_field L
  have h0 : ∀ x : (Spec (CommRingCat.of L)).picardGroup, x = 0 := fun x => Subsingleton.elim _ _
  rw [h0 (pullbackPicardHom _ _), map_zero, sub_zero]

/-- `rigidMapR` over the base itself is `rigidMap`. -/
theorem rigidMapR_self : rigidMapR c' J σ' hσ' Ab' = rigidMap c' J σ' hσ' := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp [rigidMapR, rigidMap]
    · simp [rigidMapR, rigidMap]
  · simp [rigidMapR, rigidMap]

/-- `normalise` is idempotent. -/
theorem normalise_normalise {R : Type u} [CommRing R] [Algebra Ab' R]
    (PB : (prodScheme c' π J R).picardGroup) :
    normalise c' J σ' hσ' R (normalise c' J σ' hσ' R PB) = normalise c' J σ' hσ' R PB := by
  have h := pullback_rigid_normalise c' J σ' hσ' R PB
  generalize normalise c' J σ' hσ' R PB = N at h ⊢
  show N - pullbackPicardHom _ (pullbackPicardHom _ N) = N
  rw [h, map_zero, sub_zero]

end Normalise


section Assembly

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (J : Over (Spec (CommRingCat.of Ab'))) [GrpObj J]
  (σ' : Spec (CommRingCat.of Ab') ⟶ T) (hσ' : σ' ≫ π = c'.ι)

theorem clsFor_normalise {R : Type u} [CommRing R] [Algebra Ab' R]
    (PB : (prodScheme c' π J R).picardGroup)
    {L : Type u} [Field L] (β : R →+* L) (ψ : Ab' →+* L)
    (hβ : β.comp (algebraMap Ab' R) = ψ) (b : PtsAt J ψ) :
    clsFor c' π J (normalise c' J σ' hσ' R PB) β ψ hβ b = clsFor c' π J PB β ψ hβ b := by
  subst hβ; exact cls_normalise c' J σ' hσ' PB β b

/-- A Poincaré datum with the Poincaré bundle replaced by its normalisation. -/
def PoincareData.normalised (P : PoincareData c' π J) : PoincareData c' π J where
  cov := P.cov
  PB := normalise c' J σ' hσ' P.cov.B P.PB
  generic := fun β hi he => by
    have e : cls c' π J (normalise c' J σ' hσ' P.cov.B P.PB) β = cls c' π J P.PB β :=
      funext (cls_normalise c' J σ' hσ' P.PB β)
    unfold GoodAt
    rw [e]
    exact P.generic β hi he
  genericInv := fun β β' ψ hβ hβ' hi he b => by
    rw [clsFor_normalise, clsFor_normalise]
    exact P.genericInv β β' ψ hβ hβ' hi he b

/-- **Descent of the normalised cover bundle** (fppf descent along `Spec B → D(a)` via
`exists_pullbackPicard_of_descent` and `normalise_pb_eq`, then extension over `V(a)` using
regularity; see `exists_descent_extend`). -/
theorem exists_descent_of_cover (h : GSetting k Cb U T cb j π) [IsCommMonObj J]
    [IsAbelianScheme J] (P : PoincareData c' π J) :
    ∃ PB₁ : (prodScheme c' π J Ab').picardGroup,
      pullbackPicardHom (prodMap c' J (Algebra.ofId Ab' P.cov.B)) PB₁ =
        normalise c' J σ' hσ' P.cov.B P.PB :=
  exists_descent_extend c' J σ' hσ' h P

set_option maxHeartbeats 400000 in -- needed under --full: whnf timeout at 200k in the assembly
/-- **Assembly (G version of `Export.exists_relJacobian_poincare`).** -/
theorem exists_good_of_poincareData [IsCommMonObj J] [IsAbelianScheme J] [IsDomain Ab']
    (h : GSetting k Cb U T cb j π) (M : ModelAJ c' π J) (P : PoincareData c' π J)
    (hM : ∀ {L : Type u} [Field L] (β : P.cov.B →+* L)
      (hinj : Function.Injective (β.comp (algebraMap Ab' P.cov.B)))
      (hψ : EssFT (β.comp (algebraMap Ab' P.cov.B)))
      (y : PtsAt J (β.comp (algebraMap Ab' P.cov.B)))
      (hmem : cls c' π J P.PB β y ∈
        picDegZero (baseFibreπ c' π (β.comp (algebraMap Ab' P.cov.B)))),
      M.aj _ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y) :
    ∃ PB : (prodScheme c' π J Ab').picardGroup,
      pullbackPicardHom (rigidMap c' J σ' hσ') PB = 0 ∧
      (∀ {L : Type u} [Field L] (ψ : Ab' →+* L) (y : PtsAt J ψ),
        clsFor c' π J PB ψ ψ (RingHom.comp_id ψ) y ∈ picDegZero (baseFibreπ c' π ψ)) ∧
      (∀ {L : Type u} [Field L] (ψ : Ab' →+* L) (hψ : EssFT ψ)
        (y : PtsAt J ψ) (hmem : clsFor c' π J PB ψ ψ (RingHom.comp_id ψ) y ∈
          picDegZero (baseFibreπ c' π ψ)),
          M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y) ∧
      (∀ {L : Type u} [Field L] (ψ : Ab' →+* L), Function.Injective ψ →
        Function.Injective (clsFor c' π J PB ψ ψ (RingHom.comp_id ψ))) := by
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  obtain ⟨PB₁, h1⟩ := exists_descent_of_cover c' J σ' hσ' h P
  set P' := PoincareData.normalised c' J σ' hσ' P with hP'
  have hz : pullbackPicardHom (jacMap J (Algebra.ofId Ab' P.cov.B))
      (pullbackPicardHom (rigidMapR c' J σ' hσ' Ab') PB₁) = 0 := by
    have e1 : jacMap J (Algebra.ofId Ab' P.cov.B) ≫ rigidMapR c' J σ' hσ' Ab' =
        rigidMapR c' J σ' hσ' P.cov.B ≫ prodMap c' J (Algebra.ofId Ab' P.cov.B) :=
      (rigidMapR_natural c' J σ' hσ' (Algebra.ofId Ab' P.cov.B)).symm
    calc _ = pullbackPicardHom (jacMap J (Algebra.ofId Ab' P.cov.B) ≫ rigidMapR c' J σ' hσ' Ab')
          PB₁ := by rw [pullbackPicardHom_comp_apply]
      _ = pullbackPicardHom (rigidMapR c' J σ' hσ' P.cov.B ≫ prodMap c' J (Algebra.ofId Ab' P.cov.B))
          PB₁ := by rw [e1]
      _ = 0 := by
        rw [pullbackPicardHom_comp_apply, h1]
        exact pullback_rigid_normalise c' J σ' hσ' P.cov.B P.PB
  have hdesc : IsDescentOf c' J P' (normalise c' J σ' hσ' Ab' PB₁) := by
    show pullbackPicardHom (prodMap c' J (Algebra.ofId Ab' P.cov.B))
      (normalise c' J σ' hσ' Ab' PB₁) = normalise c' J σ' hσ' P.cov.B P.PB
    rw [prodMap_normalise, h1, hz, map_zero, sub_zero]
  have hM' : ∀ {L : Type u} [Field L] (β : P'.cov.B →+* L)
      (hinj : Function.Injective (β.comp (algebraMap Ab' P'.cov.B)))
      (hψ : EssFT (β.comp (algebraMap Ab' P'.cov.B)))
      (y : PtsAt J (β.comp (algebraMap Ab' P'.cov.B)))
      (hmem : cls c' π J P'.PB β y ∈
        picDegZero (baseFibreπ c' π (β.comp (algebraMap Ab' P'.cov.B)))),
      M.aj _ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y := by
    intro L _ β hinj hψ y hmem
    have e : cls c' π J P'.PB β y = cls c' π J P.PB β y := cls_normalise c' J σ' hσ' P.PB β y
    have hmem0 : cls c' π J P.PB β y ∈
        picDegZero (baseFibreπ c' π (β.comp (algebraMap Ab' P.cov.B))) := e ▸ hmem
    have hsub : (⟨cls c' π J P'.PB β y, hmem⟩ :
        picDegZero (baseFibreπ c' π (β.comp (algebraMap Ab' P.cov.B)))) =
        ⟨cls c' π J P.PB β y, hmem0⟩ := Subtype.ext e
    exact (congrArg (fun z => M.aj _ hψ (Multiplicative.ofAdd z)) hsub).trans
      (hM β hinj hψ y hmem0)
  have H1 : ∀ {L : Type u} [Field L] (ψ : Ab' →+* L) (y : PtsAt J ψ),
      clsFor c' π J (normalise c' J σ' hσ' Ab' PB₁) ψ ψ (RingHom.comp_id ψ) y ∈
        picDegZero (baseFibreπ c' π ψ) := fun ψ y =>
    cls_degZero_of_descent c' J h P' _ hdesc ψ y
  have H2 : ∀ {L : Type u} [Field L] (ψ : Ab' →+* L) (hψ : EssFT ψ)
      (y : PtsAt J ψ) (hmem : clsFor c' π J (normalise c' J σ' hσ' Ab' PB₁) ψ ψ (RingHom.comp_id ψ) y ∈
        picDegZero (baseFibreπ c' π ψ)),
        M.aj ψ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y := fun ψ hψ y hmem =>
    cls_aj_of_descent c' J h P' _ hdesc M hM' ψ hψ y hmem
  have hadd : ∀ {L : Type u} [Field L] (ψ : Ab' →+* L) (b b' : PtsAt J ψ),
      clsFor c' π J (normalise c' J σ' hσ' Ab' PB₁) ψ ψ (RingHom.comp_id ψ) (b * b') =
        clsFor c' π J (normalise c' J σ' hσ' Ab' PB₁) ψ ψ (RingHom.comp_id ψ) b +
          clsFor c' π J (normalise c' J σ' hσ' Ab' PB₁) ψ ψ (RingHom.comp_id ψ) b' :=
    fun ψ b b' => cls_add_of_descent c' J h P' _ hdesc ψ b b'
  refine ⟨normalise c' J σ' hσ' Ab' PB₁, ?_, H1, H2,
    h3_of_ess c' J M _ H1 H2 hadd⟩
  rw [← rigidMapR_self c' J σ' hσ']
  exact pullback_rigid_normalise c' J σ' hσ' Ab' PB₁

end Assembly

section FromModel

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (J : Over (Spec (CommRingCat.of Ab'))) [GrpObj J]

section ModelCurve

variable [IsDomain Ab'] [IsCommMonObj J] [IsAbelianScheme J] (M : ModelAJ c' π J)

local notation "KK" => FractionRing Ab'

theorem hc_id : c'.ι = Spec.map (CommRingCat.ofHom (RingHom.id Ab')) ≫ c'.ι := by
  simp

/-- The identification `(T_K)_L ≅ T_{φ ∘ κ}` for the identity chart change. -/
def eI {L : Type u} [Field L] (φ : KK →+* L) :
    extCurve (baseFibreπ c' π (algebraMap Ab' KK)) φ ≅
      baseFibre c' π (φ.comp (algebraMap Ab' KK)) :=
  L2.Gen.extIso c' c' π (RingHom.id Ab') (hc_id c') (φ.comp (algebraMap Ab' KK)) φ rfl

theorem eI_hom_comp {L : Type u} [Field L] (φ : KK →+* L) :
    (eI c' φ).hom ≫ baseFibreπ c' π (φ.comp (algebraMap Ab' KK)) =
      extCurveπ (baseFibreπ c' π (algebraMap Ab' KK)) φ :=
  L2.Gen.extIso_hom_comp c' c' π (RingHom.id Ab') (hc_id c') _ φ rfl

/-- Transport `Pic⁰(T_ψ) ≃ Pic⁰((T_K)_L)`. -/
def eP {L : Type u} [Field L] (φ : KK →+* L) :
    Multiplicative (picDegZero (baseFibreπ c' π (φ.comp (algebraMap Ab' KK)))) ≃*
      Multiplicative (picDegZero (extCurveπ (baseFibreπ c' π (algebraMap Ab' KK)) φ)) :=
  picDegZeroEquiv (eI c' φ) _ _ (eI_hom_comp c' φ)

theorem eI_hom_fst {L : Type u} [Field L] (φ : KK →+* L) :
    (eI c' φ).hom ≫ pullback.fst π (Spec.map (CommRingCat.ofHom
      (φ.comp (algebraMap Ab' KK))) ≫ c'.ι) =
      extCurveι (baseFibreπ c' π (algebraMap Ab' KK)) φ ≫ baseFibreι c' π (algebraMap Ab' KK) := by
  unfold eI L2.Gen.extIso
  erw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
  unfold fibreExtIso
  erw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
  exact pullbackLeftPullbackSndIso_hom_fst _ _ _

theorem eI_natural {L L' : Type u} [Field L] [Field L'] (φ : KK →+* L) (ρ : L →+* L')
    (φ' : KK →+* L') (h : ρ.comp φ = φ')
    (g : extCurve (baseFibreπ c' π (algebraMap Ab' KK)) φ' ⟶
      extCurve (baseFibreπ c' π (algebraMap Ab' KK)) φ)
    (hg1 : g ≫ extCurveπ (baseFibreπ c' π (algebraMap Ab' KK)) φ =
      extCurveπ (baseFibreπ c' π (algebraMap Ab' KK)) φ' ≫ Spec.map (CommRingCat.ofHom ρ))
    (hg2 : g ≫ extCurveι (baseFibreπ c' π (algebraMap Ab' KK)) φ =
      extCurveι (baseFibreπ c' π (algebraMap Ab' KK)) φ') :
    g ≫ (eI c' φ).hom = (eI c' φ').hom ≫
      baseFibreMap c' π ρ (show ρ.comp (φ.comp (algebraMap Ab' KK)) = φ'.comp (algebraMap Ab' KK) by
        rw [← h]; rfl) := by
  have e1 : (eI c' φ).hom ≫ baseFibreι c' π _ =
      extCurveι (baseFibreπ c' π (algebraMap Ab' KK)) φ ≫ baseFibreι c' π (algebraMap Ab' KK) :=
    eI_hom_fst c' φ
  have e1' : (eI c' φ').hom ≫ baseFibreι c' π _ =
      extCurveι (baseFibreπ c' π (algebraMap Ab' KK)) φ' ≫ baseFibreι c' π (algebraMap Ab' KK) :=
    eI_hom_fst c' φ'
  have e2 := eI_hom_comp c' (π := π) φ
  have e2' := eI_hom_comp c' (π := π) φ'
  apply pullback.hom_ext
  · change (g ≫ (eI c' φ).hom) ≫ baseFibreι c' π _ = _ ≫ baseFibreι c' π _
    rw [Category.assoc, Category.assoc, baseFibreMap_ι, e1, e1', ← Category.assoc, hg2]
  · change (g ≫ (eI c' φ).hom) ≫ baseFibreπ c' π _ = _ ≫ baseFibreπ c' π _
    rw [Category.assoc, Category.assoc, baseFibreMap_π, e2, ← Category.assoc, e2', hg1]

/-- The Abel–Jacobi map of the generic curve, transported from `M.aj`. -/
def ajG {L : Type u} [Field L] (φ : KK →+* L) (hφ : EssFT φ) :
    Multiplicative (picDegZero (extCurveπ (baseFibreπ c' π (algebraMap Ab' KK)) φ)) →*
      PtsAt (restrictGrpObj KK J) φ :=
  (restrictPts J φ).symm.toMonoidHom.comp
    ((M.aj (φ.comp (algebraMap Ab' KK))
      (essFT_comp _ φ (essFT_algebraMap_fractionRing Ab') hφ)).comp
      (eP c' φ).symm.toMonoidHom)

theorem ajG_natural {L L' : Type u} [Field L] [Field L'] (φ : KK →+* L) (hφ : EssFT φ)
    (ρ : L →+* L') (φ' : KK →+* L') (hφ' : EssFT φ') (h : ρ.comp φ = φ')
    (g : extCurve (baseFibreπ c' π (algebraMap Ab' KK)) φ' ⟶
      extCurve (baseFibreπ c' π (algebraMap Ab' KK)) φ)
    (hg1 : g ≫ extCurveπ (baseFibreπ c' π (algebraMap Ab' KK)) φ =
      extCurveπ (baseFibreπ c' π (algebraMap Ab' KK)) φ' ≫ Spec.map (CommRingCat.ofHom ρ))
    (hg2 : g ≫ extCurveι (baseFibreπ c' π (algebraMap Ab' KK)) φ =
      extCurveι (baseFibreπ c' π (algebraMap Ab' KK)) φ')
    (x : picDegZero (extCurveπ (baseFibreπ c' π (algebraMap Ab' KK)) φ))
    (x' : picDegZero (extCurveπ (baseFibreπ c' π (algebraMap Ab' KK)) φ'))
    (hx : pullbackPicardHom g (x : (extCurve (baseFibreπ c' π (algebraMap Ab' KK)) φ).picardGroup) =
      (x' : (extCurve (baseFibreπ c' π (algebraMap Ab' KK)) φ').picardGroup)) :
    ajG c' J M φ' hφ' (Multiplicative.ofAdd x') =
      PtsAt.map (restrictGrpObj KK J) ρ h (ajG c' J M φ hφ (Multiplicative.ofAdd x)) := by
  have hρ : ρ.comp (φ.comp (algebraMap Ab' KK)) = φ'.comp (algebraMap Ab' KK) := by
    rw [← h]; rfl
  have nat := eI_natural c' φ ρ φ' h g hg1 hg2
  have key : (eI c' φ').inv ≫ g = baseFibreMap c' π ρ hρ ≫ (eI c' φ).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact nat
  apply (restrictPts J φ').injective
  unfold ajG
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    MulEquiv.apply_symm_apply]
  rw [restrictPts_map J ρ h, MulEquiv.apply_symm_apply]
  have hx0 : pullbackPicardHom (baseFibreMap c' π ρ hρ)
      ((Multiplicative.toAdd ((eP c' φ).symm (Multiplicative.ofAdd x)) : picDegZero _) :
        (baseFibre c' π (φ.comp (algebraMap Ab' KK))).picardGroup) =
      ((Multiplicative.toAdd ((eP c' φ').symm (Multiplicative.ofAdd x')) : picDegZero _) :
        (baseFibre c' π (φ'.comp (algebraMap Ab' KK))).picardGroup) := by
    show pullbackPicardHom _ (pullbackPicardHom _ _) = pullbackPicardHom _ _
    simp only [toAdd_ofAdd]
    rw [← pullbackPicardHom_comp_apply, ← hx, ← pullbackPicardHom_comp_apply, key]
  exact M.aj_natural _ _ ρ _ _ hρ _ _ hx0

/-- The generic `CurveAJ` built from a `ModelAJ`: `G.J` is the generic fibre of `J`, `G.aj` is
`M.aj` transported along `(T_K)_L ≅ T_{φ∘κ}` and `J_K(L) ≅ J(L)`. -/
def modelCurveAJ : CurveAJ (baseFibreπ c' π (algebraMap Ab' KK)) :=
  haveI : IsAbelianVariety KK (restrictGrpObj KK J) := G.isAbelianVariety_restrict J
  haveI : IsCommMonObj (restrictGrpObj KK J) :=
    isCommMonObj_of_isProper_of_geometricallyIntegral (restrictGrpObj KK J)
  { J := restrictGrpObj KK J
    grp := inferInstance
    comm := inferInstance
    abelian := inferInstance
    aj := fun {L} _ φ hφ => ajG c' J M φ hφ
    aj_injective := fun {L} _ φ hφ => by
      exact (restrictPts J φ).symm.injective.comp
        ((M.aj_injective _ _).comp (eP c' φ).symm.injective)
    aj_surjective := fun {L} _ φ hφ hσ => by
      obtain ⟨σ, hσ⟩ := hσ
      refine (restrictPts J φ).symm.surjective.comp
        ((M.aj_surjective _ _ ⟨σ ≫ (eI c' φ).hom, ?_⟩).comp (eP c' φ).symm.surjective)
      rw [Category.assoc, eI_hom_comp]; exact hσ
    aj_natural := fun {L L'} _ _ φ hφ ρ φ' hφ' h g hg1 hg2 x x' hx =>
      ajG_natural c' J M φ hφ ρ φ' hφ' h g hg1 hg2 x x' hx }

/-- The identification of the generic fibre of `J` with `G.J` is the identity. -/
def modelGenericIso : GenericIso c' π (modelCurveAJ c' J M) (RingHom.id Ab') J where
  e := fun {L} _ ψ' φ hφ => (restrictPts' J φ ψ' (hφ.trans (RingHom.comp_id _))).symm
  natural := fun {L L'} _ _ ρ ψ' φ hφ ψ'' φ'' hφ'' h h' w => by
    have h1 := restrictPts'_map J (hφ.trans (RingHom.comp_id _)) (hφ''.trans (RingHom.comp_id _))
      ρ h' h ((restrictPts' J φ ψ' (hφ.trans (RingHom.comp_id _))).symm w)
    refine (restrictPts' J φ'' ψ'' (hφ''.trans (RingHom.comp_id _))).toEquiv.injective ?_
    exact (MulEquiv.apply_symm_apply _ _).trans
      ((congrArg (PtsAt.map J ρ h) (MulEquiv.apply_symm_apply _ w).symm).trans h1.symm)

theorem aj_eq_restrict {L : Type u} [Field L] (ψ : Ab' →+* L) (φ : KK →+* L)
    (hφ : φ.comp (algebraMap Ab' KK) = ψ.comp (RingHom.id Ab')) (hφE : EssFT φ)
    (hψ : EssFT ψ) (x : Multiplicative (picDegZero (baseFibreπ c' π ψ))) :
    L2.Gen.Aj c' c' π (RingHom.id Ab') (hc_id c') (modelCurveAJ c' J M) ψ φ hφ hφE x =
      (restrictPts' J φ ψ (hφ.trans (RingHom.comp_id _))).symm (M.aj ψ hψ x) := by
  have hψ0 : ψ = φ.comp (algebraMap Ab' KK) := by
    rw [hφ]; rfl
  subst hψ0
  show ajG c' J M φ hφE (eP c' φ x) = _
  unfold ajG
  simp
  rfl

end ModelCurve

/-- An injective ring map out of a domain extends to its fraction field. -/
private theorem exists_comp_algebraMap_eq {A L : Type u} [CommRing A] [Field L] (K : Type u)
    [Field K] [Algebra A K] [IsFractionRing A K] (g : A →+* L) (hg : Function.Injective g) :
    ∃ φ : K →+* L, φ.comp (algebraMap A K) = g :=
  ⟨IsFractionRing.lift hg, RingHom.ext (IsFractionRing.lift_algebraMap hg)⟩

/-- **Poincaré data compatible with a model of Abel–Jacobi maps**.  For an abelian
scheme `J/Spec A'` with a model `M : ModelAJ c' π J`, there is Poincaré data `P` on a cover
`Spec B → D(a)` whose classifying maps `cls_β` at generic essentially-finite-type points are
inverted by `M.aj` (this pins down the sign: `-M.aj` is also a `ModelAJ`).  Route: build the
generic `CurveAJ G` (with `G.J` the generic fibre of `J`, `G.aj` = `M.aj` transported) and
`E : GenericIso c' π G id J` = identity, apply `exists_poincareData_compat`, and read off `hM` from
`Gen.AJCompat` (`Aj` unfolds to `G.aj ∘ picDegZeroEquiv extIso`, `extIso` = identity for `g = id`). -/
theorem exists_poincareData_of_modelAJ [CharZero k] (h : GSetting k Cb U T cb j π) [IsDomain Ab']
    [IsCommMonObj J] [IsAbelianScheme J] (M : ModelAJ c' π J) :
    ∃ P : PoincareData c' π J,
      ∀ {L : Type u} [Field L] (β : P.cov.B →+* L)
        (hinj : Function.Injective (β.comp (algebraMap Ab' P.cov.B)))
        (hψ : EssFT (β.comp (algebraMap Ab' P.cov.B)))
        (y : PtsAt J (β.comp (algebraMap Ab' P.cov.B)))
        (hmem : cls c' π J P.PB β y ∈
          picDegZero (baseFibreπ c' π (β.comp (algebraMap Ab' P.cov.B)))),
        M.aj _ hψ (Multiplicative.ofAdd ⟨_, hmem⟩) = y := by
  obtain ⟨P, hP⟩ := exists_poincareData_compat h c' (modelCurveAJ c' J M) c' (RingHom.id Ab')
    (fun _ _ hab => hab) (hc_id c') J (modelGenericIso c' J M)
  refine ⟨P, ?_⟩
  intro L _ β hinj hψ y hmem
  refine (exists_comp_algebraMap_eq (FractionRing Ab') _ hinj).elim fun φ hφ => ?_
  replace hφ : φ.comp (algebraMap Ab' (FractionRing Ab')) =
      (β.comp (algebraMap Ab' P.cov.B)).comp (RingHom.id Ab') := hφ.trans (RingHom.comp_id _).symm
  have hφE : EssFT φ := L2.Gen.essFT_phi c' c' (RingHom.id Ab') (hc_id c') _ hψ φ hφ
  refine (hP β hinj _ rfl φ hφ hφE y).elim fun hmem' hEq => ?_
  rw [aj_eq_restrict c' J M _ φ hφ hφE hψ] at hEq
  exact (restrictPts' J φ _ (hφ.trans (RingHom.comp_id _))).symm.toEquiv.injective hEq

end FromModel

end KLOS.Neron.Spec.G.R2.Export

end
