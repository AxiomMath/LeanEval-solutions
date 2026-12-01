module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_L2Proj
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_ExportDescent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueRestrict

set_option maxSynthPendingDepth 3

/-!
# Descent of a line bundle on `T_B ×_B J_B` along the cover `J_B → J_{A_a}`: infrastructure
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct
  Stacks.SheafOfModules KLOS.MordellWeil.Weak.Spreading KLOS.Neron.Spec
  KLOS.Neron.Spec.G.R2

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.Export

section GeomIntegral

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- Any base change of `π` (for a `GSetting`) is geometrically integral. -/
theorem geometricallyIntegral_of_isPullback (h : GSetting k Cb U T cb j π) {S X' : Scheme.{u}}
    (w : S ⟶ U) (f : X' ⟶ T) (g : X' ⟶ S) (hpb : IsPullback f g π w) :
    GeometricallyIntegral g := by
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : Smooth g := MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb ‹Smooth π›
  haveI : GeometricallyReduced g := geometricallyReduced_of_smooth g
  haveI : GeometricallyIrreducible g := by
    refine ⟨(geometrically_iff_of_isClosedUnderIsomorphisms).2 fun K _ y => ?_⟩
    have h2 := IsPullback.paste_horiz (IsPullback.of_hasPullback g y) hpb
    haveI : ConnectedSpace ↥(pullback π (y ≫ w)) := h.connected K (y ≫ w)
    haveI : Smooth (pullback.snd π (y ≫ w)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback π (y ≫ w)) ‹Smooth π›
    haveI : IsIntegral (pullback π (y ≫ w) : Scheme.{u}) :=
      Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (pullback.snd π (y ≫ w))
    haveI : IsIntegral (pullback g y : Scheme.{u}) := by
      let e := h2.isoPullback
      haveI : Nonempty ↥(pullback g y) := ⟨e.inv (Classical.arbitrary _)⟩
      exact isIntegral_of_isOpenImmersion e.hom
    infer_instance
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible g

end GeomIntegral

section Squares

open KLOS.Neron.Spec.G.R2.L4Aux (prodMap jacMap)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (J : Over (Spec (CommRingCat.of Ab'))) [GrpObj J]
  {B D : Type u} [CommRing B] [CommRing D] [Algebra Ab' B] [Algebra Ab' D]

/-- `J_D → J_B` is the base change of `Spec D → Spec B`. -/
theorem jacMap_isPullback (β : B →ₐ[Ab'] D) :
    IsPullback (jacMap J β) (restrictGrpObj D J).hom (restrictGrpObj B J).hom
      (Spec.map (CommRingCat.ofHom β.toRingHom)) := by
  have hb : Spec.map (CommRingCat.ofHom β.toRingHom) ≫ specAlg Ab' B = specAlg Ab' D := by
    rw [specAlg, specAlg, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => (β.commutes x)))
  have s : IsPullback (jacMap J β ≫ pullback.fst J.hom (specAlg Ab' B)) (restrictGrpObj D J).hom
      J.hom (Spec.map (CommRingCat.ofHom β.toRingHom) ≫ specAlg Ab' B) := by
    rw [hb]
    have : jacMap J β ≫ pullback.fst J.hom (specAlg Ab' B) = pullback.fst J.hom (specAlg Ab' D) :=
      pullback.lift_fst _ _ _
    rw [this]
    exact IsPullback.of_hasPullback J.hom (specAlg Ab' D)
  exact IsPullback.of_right s (by
      change jacMap J β ≫ pullback.snd J.hom (specAlg _ B) = pullback.snd J.hom (specAlg _ D) ≫ _
      exact pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback J.hom (specAlg Ab' B))

theorem prodMap_eq_L2 (β : B →ₐ[Ab'] D) :
    prodMap c' J β = (L2.prodMap c' π J β.toRingHom (RingHom.ext β.commutes)) := by
  apply L2.prod_hom_ext
  · rw [L2.prodMap_pT]
    simp [L2.pT, prodMap, L4Aux.relMap]
  · rw [L2.prodMap_pJ]
    have e2 : jacMap J β ≫ L2.jFst J B = L2.jFst J D := pullback.lift_fst _ _ _
    unfold L2.pJ
    have e3 := L4Aux.prodMap_snd (π := π) c' J β
    calc prodMap c' J β ≫ pullback.snd _ _ ≫ L2.jFst J B
        = (prodMap c' J β ≫ pullback.snd _ _) ≫ L2.jFst J B := (Category.assoc _ _ _).symm
      _ = (pullback.snd _ _ ≫ jacMap J β) ≫ L2.jFst J B := by rw [e3]
      _ = _ := by rw [Category.assoc, e2]
  · rw [L2.prodMap_pR]
    simp [L2.pR, prodMap, L4Aux.relMap]

/-- `X_D = T_D ×_D J_D → X_B = T_B ×_B J_B` is the base change of `J_D → J_B`. -/
theorem prodMap_isPullback (β : B →ₐ[Ab'] D) :
    IsPullback (prodMap c' J β) (pullback.snd _ _ : prodScheme c' π J D ⟶ _)
      (pullback.snd _ _ : prodScheme c' π J B ⟶ _) (jacMap J β) := by
  have h1 := L2.prodMap_isPullback c' π J β.toRingHom (RingHom.ext β.commutes)
  rw [← prodMap_eq_L2] at h1
  refine IsPullback.of_bot ?_ (L4Aux.prodMap_snd c' J β |>.symm.symm) (jacMap_isPullback J β)
  rw [L2.pR_eq, L2.pR_eq] at h1
  simpa using h1

variable {E : Type u} [CommRing E] [Algebra Ab' E]

theorem jacMap_jFst (β : B →ₐ[Ab'] D) :
    jacMap J β ≫ L2.jFst J B = L2.jFst J D :=
  pullback.lift_fst _ _ _

theorem jac_hom_ext {Z : Scheme.{u}} {x y : Z ⟶ (restrictGrpObj B J).left}
    (h1 : x ≫ L2.jFst J B = y ≫ L2.jFst J B)
    (h2 : x ≫ (restrictGrpObj B J).hom = y ≫ (restrictGrpObj B J).hom) : x = y :=
  pullback.hom_ext h1 h2

theorem jacMap_comp (β : B →ₐ[Ab'] D) (γ : D →ₐ[Ab'] E) :
    jacMap J γ ≫ jacMap J β = jacMap J (γ.comp β) := by
  refine jac_hom_ext J ?_ ?_
  · rw [Category.assoc, jacMap_jFst, jacMap_jFst, jacMap_jFst]
  · rw [Category.assoc, L4Aux.jacMap_snd, ← Category.assoc, L4Aux.jacMap_snd, Category.assoc,
      L4Aux.jacMap_snd, ← Spec.map_comp]
    rfl

theorem prodMap_comp (β : B →ₐ[Ab'] D) (γ : D →ₐ[Ab'] E) :
    prodMap (π := π) c' J γ ≫ prodMap c' J β = prodMap c' J (γ.comp β) := by
  rw [prodMap_eq_L2 (π := π) c' J, prodMap_eq_L2 (π := π) c' J, prodMap_eq_L2 (π := π) c' J, L2.prodMap_comp]
  rfl

/-- The square `J_E → J_B ⇉ J_A` for a pullback square of spectra. -/
theorem jacMap_isPullback_pair {A : Type u} [CommRing A] [Algebra Ab' A] (β : A →ₐ[Ab'] B)
    (i₁ i₂ : B →ₐ[Ab'] E)
    (hS : IsPullback (Spec.map (CommRingCat.ofHom i₂.toRingHom))
      (Spec.map (CommRingCat.ofHom i₁.toRingHom))
      (Spec.map (CommRingCat.ofHom β.toRingHom)) (Spec.map (CommRingCat.ofHom β.toRingHom)))
    (hcomm : i₂.comp β = i₁.comp β) :
    IsPullback (jacMap J i₂) (jacMap J i₁) (jacMap J β) (jacMap J β) := by
  have M := jacMap_isPullback J i₂
  have s := M.paste_vert hS
  refine IsPullback.of_bot ?_ ?_ (jacMap_isPullback J β)
  · rw [L4Aux.jacMap_snd, L4Aux.jacMap_snd]
    exact s
  · rw [jacMap_comp, jacMap_comp, hcomm]

end Squares

section Main

open KLOS.Neron.Spec.R2.Export (baseMap rigidSec exists_pullbackPicard_of_descent)
open KLOS.Neron.Spec.G.R2.L4Aux (prodMap jacMap)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}}
  {cb : Cb ⟶ Spec (CommRingCat.of k)} {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (J : Over (Spec (CommRingCat.of Ab'))) [GrpObj J]
  (σ' : Spec (CommRingCat.of Ab') ⟶ T) (hσ' : σ' ≫ π = c'.ι)

/-- Cocycle condition for the normalised cover bundle (helper for `exists_descent_Aa`). -/
private theorem cocycle_aux (h : GSetting k Cb U T cb j π) [IsCommMonObj J] [IsAbelianScheme J]
    (P : PoincareData c' π J) :
    let A := Localization.Away P.cov.a
    let β : A →ₐ[Ab'] P.cov.B := IsScalarTower.toAlgHom Ab' A P.cov.B
    let hpb := prodMap_isPullback (π := π) c' J β
    let e := hpb.isoPullback
    let Nb := normalise c' J σ' hσ' P.cov.B P.PB
    let p := projJR c' (π := π) J A
    let q := jacMap J β
    ∀ {Y : Scheme.{u}} (c : Y ⟶ _) (a b : Y ⟶ _) (ha : a ≫ q = c) (hb : b ≫ q = c),
      pullbackPicardHom (baseMap p q c a ha) (pullbackPicardHom e.inv Nb) =
        pullbackPicardHom (baseMap p q c b hb) (pullbackPicardHom e.inv Nb) := by
  intro A β hpb e Nb p q Y c a b ha hb
  have einv_fst : e.inv ≫ prodMap c' J β = pullback.fst p q := hpb.isoPullback_inv_fst
  have einv_snd : e.inv ≫ pullback.snd _ _ = pullback.snd p q := hpb.isoPullback_inv_snd
  let iL : P.cov.B →ₐ[Ab'] tensorB P :=
    (Algebra.TensorProduct.includeLeft : P.cov.B →ₐ[A] tensorB P).restrictScalars Ab'
  let iR : P.cov.B →ₐ[Ab'] tensorB P :=
    (Algebra.TensorProduct.includeRight : P.cov.B →ₐ[A] tensorB P).restrictScalars Ab'
  have hS : IsPullback (Spec.map (CommRingCat.ofHom iL.toRingHom))
      (Spec.map (CommRingCat.ofHom iR.toRingHom))
      (Spec.map (CommRingCat.ofHom β.toRingHom)) (Spec.map (CommRingCat.ofHom β.toRingHom)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A P.cov.B P.cov.B)
  have hcomm : iL.comp β = iR.comp β := by
    apply AlgHom.ext
    intro x
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul (R := A) x
  have L := jacMap_isPullback_pair J β iR iL hS hcomm
  have hab := ha.trans hb.symm
  have hℓ1 := L.lift_fst a b hab
  have hℓ2 := L.lift_snd a b hab
  let ℓ := L.lift a b hab
  have hX := prodMap_isPullback (π := π) c' J iL
  have hbm_snd : ∀ (a' : Y ⟶ (restrictGrpObj P.cov.B J).left) (ha' : a' ≫ q = c),
      baseMap p q c a' ha' ≫ pullback.snd p q = pullback.snd p c ≫ a' := fun a' ha' => by
    simp [baseMap]
  have hbm_fst : ∀ (a' : Y ⟶ (restrictGrpObj P.cov.B J).left) (ha' : a' ≫ q = c),
      baseMap p q c a' ha' ≫ pullback.fst p q = pullback.fst p c := fun a' ha' => by
    simp [baseMap]
  have hcondθ : (baseMap p q c a ha ≫ e.inv) ≫ projJR c' (π := π) J P.cov.B =
      (pullback.snd p c ≫ ℓ) ≫ jacMap J iL := by
    rw [Category.assoc, einv_snd, hbm_snd, Category.assoc, hℓ1]
  let θ := hX.lift (baseMap p q c a ha ≫ e.inv) (pullback.snd p c ≫ ℓ) hcondθ
  have hθ1 : θ ≫ prodMap c' J iL = baseMap p q c a ha ≫ e.inv := hX.lift_fst _ _ _
  have hθ2 : θ ≫ projJR c' (π := π) J (tensorB P) = pullback.snd p c ≫ ℓ :=
    hX.lift_snd _ _ _
  have hθR : θ ≫ prodMap c' J iR = baseMap p q c b hb ≫ e.inv := by
    refine hpb.hom_ext ?_ ?_
    · rw [Category.assoc, prodMap_comp, ← hcomm, ← prodMap_comp, ← Category.assoc, hθ1,
        Category.assoc, Category.assoc, einv_fst, hbm_fst, hbm_fst]
    · rw [Category.assoc, L4Aux.prodMap_snd, ← Category.assoc, hθ2, Category.assoc, hℓ2,
        Category.assoc, einv_snd, hbm_snd]
  calc pullbackPicardHom (baseMap p q c a ha) (pullbackPicardHom e.inv Nb)
      = pullbackPicardHom (baseMap p q c a ha ≫ e.inv) Nb :=
        (pullbackPicardHom_comp_apply _ _ _).symm
    _ = pullbackPicardHom (θ ≫ prodMap c' J iL) Nb :=
        (congrArg (fun f => pullbackPicardHom f Nb) hθ1).symm
    _ = pullbackPicardHom θ (pullbackPicardHom (prodMap c' J iL) Nb) :=
        pullbackPicardHom_comp_apply _ _ _
    _ = pullbackPicardHom θ (pullbackPicardHom (prodMap c' J iR) Nb) :=
        congrArg (pullbackPicardHom θ) (normalise_pb_eq h P σ' hσ')
    _ = pullbackPicardHom (θ ≫ prodMap c' J iR) Nb :=
        (pullbackPicardHom_comp_apply _ _ _).symm
    _ = pullbackPicardHom (baseMap p q c b hb ≫ e.inv) Nb :=
        congrArg (fun f => pullbackPicardHom f Nb) hθR
    _ = _ := pullbackPicardHom_comp_apply _ _ _

/-- **Descent over `D(a)`**: the normalised cover bundle descends along `Spec B → D(a)` to a line
bundle on `T_{A'_a} ×_{A'_a} J_{A'_a}`. -/
theorem exists_descent_Aa (h : GSetting k Cb U T cb j π) [IsCommMonObj J] [IsAbelianScheme J]
    (P : PoincareData c' π J) :
    ∃ N : (prodScheme c' π J (Localization.Away P.cov.a)).picardGroup,
      pullbackPicardHom (prodMap c' J
          (IsScalarTower.toAlgHom Ab' (Localization.Away P.cov.a) P.cov.B)) N =
        normalise c' J σ' hσ' P.cov.B P.PB := by
  let A := Localization.Away P.cov.a
  let β : A →ₐ[Ab'] P.cov.B := IsScalarTower.toAlgHom Ab' A P.cov.B
  haveI : Flat (Spec.map (CommRingCat.ofHom β.toRingHom)) :=
    (inferInstance : Flat (Spec.map (CommRingCat.ofHom (algebraMap A P.cov.B))))
  haveI : Surjective (Spec.map (CommRingCat.ofHom β.toRingHom)) :=
    (inferInstance : Surjective (Spec.map (CommRingCat.ofHom (algebraMap A P.cov.B))))
  haveI : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom β.toRingHom)) :=
    (inferInstance : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (algebraMap A P.cov.B))))
  have hpbJ := jacMap_isPullback J β
  haveI : Flat (jacMap J β) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpbJ.flip ‹_›
  haveI : Surjective (jacMap J β) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpbJ.flip ‹_›
  haveI : LocallyOfFinitePresentation (jacMap J β) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpbJ.flip ‹_›
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsProper (projJR c' (π := π) J A) := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI : Flat (projJR c' (π := π) J A) := inferInstanceAs (Flat (pullback.snd _ _))
  haveI : LocallyOfFinitePresentation (projJR c' (π := π) J A) :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd _ _))
  haveI : GeometricallyIntegral (projJR c' (π := π) J A) :=
    geometricallyIntegral_of_isPullback h _ _ _
      (IsPullback.paste_horiz
        (IsPullback.of_hasPullback (relπ c' π (algebraMap Ab' A)) (restrictGrpObj A J).hom)
        (IsPullback.of_hasPullback π (Spec.map (CommRingCat.ofHom (algebraMap Ab' A)) ≫ c'.ι)))
  have hpb := prodMap_isPullback (π := π) c' J β
  let e := hpb.isoPullback
  let Nb := normalise c' J σ' hσ' P.cov.B P.PB
  let p := projJR c' (π := π) J A
  let q := jacMap J β
  let s := rigidMapR c' J σ' hσ' A
  have hs : s ≫ p = 𝟙 _ := rigidMapR_projJR c' J σ' hσ' A
  have einv_fst : e.inv ≫ prodMap c' J β = pullback.fst p q := hpb.isoPullback_inv_fst
  have einv_snd : e.inv ≫ pullback.snd _ _ = pullback.snd p q := hpb.isoPullback_inv_snd
  have hrigid : rigidSec p q s hs ≫ e.inv = rigidMapR c' J σ' hσ' P.cov.B := by
    refine hpb.hom_ext ?_ ?_
    · rw [Category.assoc, einv_fst]
      calc rigidSec p q s hs ≫ pullback.fst p q = q ≫ s := pullback.lift_fst _ _ _
        _ = _ := (rigidMapR_natural c' J σ' hσ' β).symm
    · rw [Category.assoc, einv_snd]
      calc rigidSec p q s hs ≫ pullback.snd p q = 𝟙 _ := pullback.lift_snd _ _ _
        _ = _ := (rigidMapR_projJR c' J σ' hσ' P.cov.B).symm
  have hrig : pullbackPicardHom (rigidSec p q s hs) (pullbackPicardHom e.inv Nb) = 0 := by
    rw [← pullbackPicardHom_comp_apply, hrigid]
    exact pullback_rigid_normalise c' J σ' hσ' P.cov.B P.PB
  have hcocycle : ∀ {Y : Scheme.{u}} (c : Y ⟶ _) (a b : Y ⟶ _) (ha : a ≫ q = c) (hb : b ≫ q = c),
      pullbackPicardHom (baseMap p q c a ha) (pullbackPicardHom e.inv Nb) =
        pullbackPicardHom (baseMap p q c b hb) (pullbackPicardHom e.inv Nb) :=
    fun c a b ha hb => cocycle_aux c' J σ' hσ' h P c a b ha hb
  obtain ⟨N, hN⟩ := exists_pullbackPicard_of_descent p q s hs
    (fun g => isIso_c_pullback_snd p g) (pullbackPicardHom e.inv Nb) hrig hcocycle
  refine ⟨N, ?_⟩
  have ehom : e.hom ≫ pullback.fst p q = prodMap c' J β := hpb.isoPullback_hom_fst
  calc pullbackPicardHom (prodMap c' J β) N
      = pullbackPicardHom (e.hom ≫ pullback.fst p q) N :=
        congrArg (fun f => pullbackPicardHom f N) ehom.symm
    _ = pullbackPicardHom e.hom (pullbackPicardHom (pullback.fst p q) N) :=
        pullbackPicardHom_comp_apply _ _ _
    _ = pullbackPicardHom e.hom (pullbackPicardHom e.inv Nb) :=
        congrArg (pullbackPicardHom e.hom) hN
    _ = pullbackPicardHom (e.hom ≫ e.inv) Nb := (pullbackPicardHom_comp_apply _ _ _).symm
    _ = Nb := (congrArg (fun f => pullbackPicardHom f Nb) e.hom_inv_id).trans
        (congrArg (fun m => m Nb) (pullbackPicardHom_id _))

/-- **Descent of the normalised cover bundle to the whole base**: the bundle on `T_{A'_a} ×_{A'_a} J_{A'_a}`
from `exists_descent_Aa` extends over the open `T_{A'_a} ×_{A'_a} J_{A'_a} ⊂ T_{A'} ×_{A'} J` (regular),
since `Pic` of a regular scheme surjects onto `Pic` of an open subscheme. -/
theorem exists_descent_extend (h : GSetting k Cb U T cb j π) [IsCommMonObj J] [IsAbelianScheme J]
    (P : PoincareData c' π J) :
    ∃ PB₁ : (prodScheme c' π J Ab').picardGroup,
      pullbackPicardHom (prodMap c' J (Algebra.ofId Ab' P.cov.B)) PB₁ =
        normalise c' J σ' hσ' P.cov.B P.PB := by
  obtain ⟨N, hN⟩ := exists_descent_Aa c' J σ' hσ' h P
  let A := Localization.Away P.cov.a
  let β : A →ₐ[Ab'] P.cov.B := IsScalarTower.toAlgHom Ab' A P.cov.B
  let ι := prodMap (π := π) c' J (Algebra.ofId Ab' A)
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Algebra.ofId Ab' A).toRingHom)) :=
    inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Ab' A))))
  haveI : IsOpenImmersion ι := by
    have h1 := L2.prodMap_isPullback c' π J (Algebra.ofId Ab' A).toRingHom
      (RingHom.ext (Algebra.ofId Ab' A).commutes)
    rw [← prodMap_eq_L2] at h1
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback h1.flip ‹_›
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : SmoothOfRelativeDimension 1 (relπ c' π (algebraMap Ab' Ab')) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback π _) h.smooth
  haveI : SmoothOfRelativeDimension 1 (projJR c' (π := π) J Ab') :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback _ _) inferInstance
  haveI : Smooth (projJR c' (π := π) J Ab') := SmoothOfRelativeDimension.smooth 1 _
  haveI : Smooth (restrictGrpObj Ab' J).hom := L4Aux.abelianScheme_smooth (restrictGrpObj Ab' J)
  have hreg : IsRegular (prodScheme c' π J Ab') :=
    isRegular_of_smooth_over_regular (R := Ab')
      (projJR c' (π := π) J Ab' ≫ (restrictGrpObj Ab' J).hom)
  haveI : LocallyOfFiniteType (projJR c' (π := π) J Ab' ≫ (restrictGrpObj Ab' J).hom) :=
    inferInstance
  haveI : IsLocallyNoetherian (prodScheme c' π J Ab') :=
    LocallyOfFiniteType.isLocallyNoetherian
      (projJR c' (π := π) J Ab' ≫ (restrictGrpObj Ab' J).hom)
  have hUFD : ∀ x : prodScheme c' π J Ab', UniqueFactorizationMonoid
      ((prodScheme c' π J Ab').presheaf.stalk x) := by
    intro x
    obtain ⟨-, hreg'⟩ := ((isRegular_tfae (prodScheme c' π J Ab')).out 1 2).mp hreg
    haveI := hreg' x
    exact IsRegularLocalRing.uniqueFactorizationMonoid _
  obtain ⟨PB₁, hPB₁⟩ := KLOS.Descent.Glue.surjective_pullbackPicardHom_of_ufd hUFD ι N
  refine ⟨PB₁, ?_⟩
  have hc : prodMap c' J β ≫ ι = prodMap c' J (Algebra.ofId Ab' P.cov.B) := by
    rw [prodMap_comp]
    congr 1
    exact Subsingleton.elim _ _
  rw [← hc, pullbackPicardHom_comp_apply, hPB₁, hN]

end Main

end KLOS.Neron.Spec.G.R2.Export

end
