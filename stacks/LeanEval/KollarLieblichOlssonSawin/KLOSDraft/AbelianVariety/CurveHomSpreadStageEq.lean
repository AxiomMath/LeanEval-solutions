module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSpreadPts
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSpreadConv
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSpreadMon
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2a.Eq

set_option maxSynthPendingDepth 3

/-!
# Pass 2: the homomorphism property spreads
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.Descent
open scoped CategoryTheory.Obj CategoryTheory.MonObj

universe u

namespace KLOS.Descent.Spread

variable {k : Type u} [Field k]

section Inst

variable (Alb : Over (Spec (CommRingCat.of k))) [GrpObj Alb] [IsAbelianVariety k Alb]
  (R : Type u) [CommRing R] [Algebra k R]

instance albLFP : LocallyOfFinitePresentation ((baseChangeFun k R).obj Alb).hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd Alb.hom (specStruct k R)))

instance albQC : QuasiCompact ((baseChangeFun k R).obj Alb).hom :=
  inferInstanceAs (QuasiCompact (pullback.snd Alb.hom (specStruct k R)))

instance albQS : QuasiSeparated ((baseChangeFun k R).obj Alb).hom :=
  inferInstanceAs (QuasiSeparated (pullback.snd Alb.hom (specStruct k R)))

end Inst

section InstJ

variable {A : Type u} [CommRing A] (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
  [IsAbelianScheme J] (f : A)

instance jlocLFP : LocallyOfFinitePresentation (Jloc f J).hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.hom (locMap f)))

instance jlocQC : QuasiCompact (Jloc f J).hom :=
  inferInstanceAs (QuasiCompact (pullback.snd J.hom (locMap f)))

instance jlocQS : QuasiSeparated (Jloc f J).hom := by
  haveI h1 : IsProper J.hom := ‹IsAbelianScheme J›.toIsProper
  haveI h2 : IsSeparated J.hom := h1.toIsSeparated
  haveI h3 : QuasiSeparated J.hom := IsSeparated.instQuasiSeparated J.hom
  exact inferInstanceAs (QuasiSeparated (pullback.snd J.hom (locMap f)))

end InstJ

section Tensor

variable {S : Scheme.{u}} (X : Over S) [LocallyOfFinitePresentation X.hom] [QuasiCompact X.hom]
  [QuasiSeparated X.hom]

instance tensorLFP : LocallyOfFinitePresentation (X ⊗ X).hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.fst X.hom X.hom ≫ X.hom))

instance tensorQC : QuasiCompact (X ⊗ X).hom :=
  inferInstanceAs (QuasiCompact (pullback.fst X.hom X.hom ≫ X.hom))

instance tensorQS : QuasiSeparated (X ⊗ X).hom :=
  inferInstanceAs (QuasiSeparated (pullback.fst X.hom X.hom ≫ X.hom))

end Tensor

section Compat

variable {A : Type u} [CommRing A] [Algebra k A] [IsDomain A]

/-- The comparison `Alb_F ≅ (Alb_{A_t})_F` has first projection `iota`. -/
theorem cvX_left_fst (Alb : Over (Spec (CommRingCat.of k))) (t : A) (ht : t ≠ 0) :
    (cvIso (sigma t ht) (specStruct k (Localization.Away t)) (specStruct k (FractionRing A))
      (sigma_comp_specStruct t ht) Alb).hom.left ≫
      pullback.fst ((baseChangeFun k (Localization.Away t)).obj Alb).hom (sigma t ht) =
    iota Alb t ht := by
  rw [cvIso_hom_left_fst_eq]
  rfl

/-- `Alb_F ≅ (Alb_{A_t})_F`. -/
def cvXg (Alb : Over (Spec (CommRingCat.of k))) (t : A) (ht : t ≠ 0) :
    (baseChangeFun k (FractionRing A)).obj Alb ≅
      (Over.pullback (sigma t ht)).obj ((baseChangeFun k (Localization.Away t)).obj Alb) :=
  cvIso (sigma t ht) (specStruct k (Localization.Away t)) (specStruct k (FractionRing A))
    (sigma_comp_specStruct t ht) Alb

/-- `𝒥_F ≅ (𝒥_t)_F`. -/
def cvYg (J : Over (Spec (CommRingCat.of A))) (t : A) (ht : t ≠ 0) :
    Jgen J ≅ (Over.pullback (sigma t ht)).obj (Jloc t J) :=
  cvIso (sigma t ht) (locMap t) (genMap A) (sigma_comp_locMap t ht) J

/-- The compatibility with `lamF`, in `Over (Spec F)`. -/
theorem compat_of_core (J : Over (Spec (CommRingCat.of A))) [GrpObj J]
    (Alb : Over (Spec (CommRingCat.of k))) [GrpObj Alb]
    (lamF : (baseChangeFun k (FractionRing A)).obj Alb ⟶ Jgen J) (t : A) (ht : t ≠ 0)
    (u : (baseChangeFun k (Localization.Away t)).obj Alb ⟶ Jloc t J)
    (hC : iota Alb t ht ≫ u.left ≫ fstLoc t J = lamF.left ≫ genFst J) :
    (cvXg Alb t ht).hom ≫ (Over.pullback (sigma t ht)).map u = lamF ≫ (cvYg J t ht).hom := by
  apply pb2_ext
  have e1 : (cvIso (sigma t ht) (specStruct k (Localization.Away t)) (specStruct k (FractionRing A))
      (sigma_comp_specStruct t ht) Alb).hom.left ≫ ((Over.pullback (sigma t ht)).map u).left ≫
        pullback.fst (Jloc t J).hom (sigma t ht) ≫ fstLoc t J =
      lamF.left ≫ genFst J := by
    have h1 := (reassoc_of% (pullbackMap_left_fst (τ := sigma t ht) u)) (fstLoc t J)
    have h2 := (reassoc_of% (cvX_left_fst Alb t ht)) (u.left ≫ fstLoc t J)
    erw [h1, h2]
    exact hC
  have e2 := cvIso_hom_left_fst (sigma t ht) (locMap t) (genMap A) (sigma_comp_locMap t ht) J
  have e3 : lamF.left ≫ (cvIso (sigma t ht) (locMap t) (genMap A) (sigma_comp_locMap t ht) J).hom.left ≫
      pullback.fst ((Over.pullback (locMap t)).obj J).hom (sigma t ht) ≫ fstLoc t J =
      lamF.left ≫ genFst J := congrArg (lamF.left ≫ ·) e2
  have e1' : Over.Hom.left ((cvIso (sigma t ht) (specStruct k (Localization.Away t))
        (specStruct k (FractionRing A)) (sigma_comp_specStruct t ht) Alb).hom ≫
        (Over.pullback (sigma t ht)).map u) ≫
      (pullback.fst ((Over.pullback (locMap t)).obj J).hom (sigma t ht) ≫
        pullback.fst J.hom (locMap t)) = lamF.left ≫ genFst J := by
    show (_ ≫ _) ≫ _ = _
    rw [Category.assoc]
    exact e1
  have e3' : Over.Hom.left (lamF ≫ (cvIso (sigma t ht) (locMap t) (genMap A)
        (sigma_comp_locMap t ht) J).hom) ≫
      (pullback.fst ((Over.pullback (locMap t)).obj J).hom (sigma t ht) ≫
        pullback.fst J.hom (locMap t)) = lamF.left ≫ genFst J := by
    show (_ ≫ _) ≫ _ = _
    rw [Category.assoc]
    exact e3
  exact e1'.trans e3'.symm

theorem iota_comp_cv (Alb : Over (Spec (CommRingCat.of k))) (t t₁ : A) (ht : t ≠ 0) (ht₁ : t₁ ≠ 0)
    (ρ : Spec (CommRingCat.of (Localization.Away t₁)) ⟶ Spec (CommRingCat.of (Localization.Away t)))
    (hσ : sigma t₁ ht₁ ≫ ρ = sigma t ht)
    (hρ : ρ ≫ specStruct k (Localization.Away t) = specStruct k (Localization.Away t₁)) :
    iota Alb t₁ ht₁ ≫ (cvIso ρ (specStruct k (Localization.Away t)) (specStruct k (Localization.Away t₁))
      hρ Alb).hom.left ≫ pullback.fst ((baseChangeFun k (Localization.Away t)).obj Alb).hom ρ =
    iota Alb t ht := by
  rw [cvIso_hom_left_fst_eq]
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, iota_fst, iota_fst]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, iota_snd, iota_snd, Category.assoc,
      hσ]

end Compat

section Conv2

variable {A : Type u} [CommRing A] [Algebra k A]

/-- `Alb_{t₁} ≅ (Alb_t)_{t₁}`. -/
def cvXl (Alb : Over (Spec (CommRingCat.of k))) {t t₁ : A}
    (ρ : Spec (CommRingCat.of (Localization.Away t₁)) ⟶ Spec (CommRingCat.of (Localization.Away t)))
    (h : ρ ≫ specStruct k (Localization.Away t) = specStruct k (Localization.Away t₁)) :
    (baseChangeFun k (Localization.Away t₁)).obj Alb ≅
      (Over.pullback ρ).obj ((baseChangeFun k (Localization.Away t)).obj Alb) :=
  cvIso ρ (specStruct k (Localization.Away t)) (specStruct k (Localization.Away t₁)) h Alb

/-- `𝒥_{t₁} ≅ (𝒥_t)_{t₁}`. -/
def cvYl (J : Over (Spec (CommRingCat.of A))) {t t₁ : A}
    (ρ : Spec (CommRingCat.of (Localization.Away t₁)) ⟶ Spec (CommRingCat.of (Localization.Away t)))
    (h : ρ ≫ locMap t = locMap t₁) :
    Jloc t₁ J ≅ (Over.pullback ρ).obj (Jloc t J) :=
  cvIso ρ (locMap t) (locMap t₁) h J

end Conv2

section Main

open KLOS.MordellWeil.Weak.Spreading.E2c KLOS.MordellWeil.Weak.Spreading

variable {A : Type u} [CommRing A] [Algebra k A] [IsDomain A] [IsNoetherianRing A]

theorem exists_monHom_stage (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] (Alb : Over (Spec (CommRingCat.of k))) [GrpObj Alb] [IsCommMonObj Alb]
    [IsAbelianVariety k Alb] (lamF : (baseChangeFun k (FractionRing A)).obj Alb ⟶ Jgen J)
    [IsMonHom lamF] (t : A) (ht : t ≠ 0)
    (u : (baseChangeFun k (Localization.Away t)).obj Alb ⟶ Jloc t J)
    (hC : iota Alb t ht ≫ u.left ≫ fstLoc t J = lamF.left ≫ genFst J) :
    ∃ (t₁ : A) (ht₁ : t₁ ≠ 0)
      (lam : (baseChangeFun k (Localization.Away t₁)).obj Alb ⟶ Jloc t₁ J)
      (_ : IsMonHom lam), iota Alb t₁ ht₁ ≫ lam.left ≫ fstLoc t₁ J = lamF.left ≫ genFst J := by
  letI : Algebra (Localization.Away t) (FractionRing A) :=
    (toFrac (FractionRing A) ht).toAlgebra
  haveI : IsScalarTower A (Localization.Away t) (FractionRing A) :=
    IsScalarTower.of_algebraMap_eq (fun x => (toFrac_algebraMap ht x).symm)
  have hmon : IsMonHom ((Over.pullback (sigma t ht)).map u) := by
    have e := compat_of_core J Alb lamF t ht u hC
    set cvX := cvXg Alb t ht with hcvX
    set cvY := cvYg J t ht with hcvY
    have e2 : (Over.pullback (sigma t ht)).map u = cvX.inv ≫ lamF ≫ cvY.hom := by
      have e3 := congrArg (fun z => cvX.inv ≫ z) e
      exact ((Iso.inv_hom_id_assoc cvX ((Over.pullback (sigma t ht)).map u)).symm).trans e3
    rw [e2]
    haveI : IsMonHom cvX.hom := cvIso_isMonHom _ _ _ _ Alb
    haveI : IsMonHom cvY.hom := cvIso_isMonHom _ _ _ _ J
    have i1 : IsMonHom cvX.inv := inferInstance
    have i2 : IsMonHom (lamF ≫ cvY.hom) := inferInstance
    infer_instance
  have hfg : (Over.pullback (specAlg (Localization.Away t) (FractionRing A))).map
        (μ[(baseChangeFun k (Localization.Away t)).obj Alb] ≫ u) =
      (Over.pullback (specAlg (Localization.Away t) (FractionRing A))).map
        ((u ⊗ₘ u) ≫ μ[Jloc t J]) :=
    map_mul_comp_of_isMonHom (Over.pullback (sigma t ht)) u
  obtain ⟨t', ht'0, H⟩ := E2a.exists_eq_stage (R := A) (K' := FractionRing A) ht
    (R₁ := Localization.Away t) ((baseChangeFun k (Localization.Away t)).obj Alb ⊗
      (baseChangeFun k (Localization.Away t)).obj Alb) (Jloc t J) _ _ hfg
  have ht₁ : t * t' ≠ 0 := mul_ne_zero ht ht'0
  have hdvd : t ∣ t * t' := dvd_mul_right t t'
  letI : Algebra (Localization.Away t) (Localization.Away (t * t')) :=
    (toStage t (Localization.Away t) hdvd).toAlgebra
  haveI : IsScalarTower A (Localization.Away t) (Localization.Away (t * t')) :=
    IsScalarTower.of_algebraMap_eq (fun x => (toStage_algebraMap hdvd x).symm)
  have H1 := H (t * t') (dvd_mul_left t' t) (Localization.Away (t * t'))
  have hmon₁ : IsMonHom ((Over.pullback (specAlg (Localization.Away t)
      (Localization.Away (t * t')))).map u) := isMonHom_map_of_mul _ u H1
  set ρ := specAlg (Localization.Away t) (Localization.Away (t * t')) with hρdef
  have hρA : ∀ x : A, algebraMap (Localization.Away t) (Localization.Away (t * t'))
      (algebraMap A (Localization.Away t) x) = algebraMap A (Localization.Away (t * t')) x :=
    fun x => toStage_algebraMap hdvd x
  have hρk : ∀ x : k, algebraMap (Localization.Away t) (Localization.Away (t * t'))
      (algebraMap k (Localization.Away t) x) = algebraMap k (Localization.Away (t * t')) x := by
    intro x
    rw [IsScalarTower.algebraMap_apply k A (Localization.Away t),
      IsScalarTower.algebraMap_apply k A (Localization.Away (t * t')), hρA]
  have hρ₁ : ρ ≫ specStruct k (Localization.Away t) = specStruct k (Localization.Away (t * t')) := by
    unfold specStruct
    rw [hρdef]
    unfold specAlg
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact hρk x
  have hρ₂ : ρ ≫ locMap t = locMap (t * t') := by
    unfold locMap
    rw [hρdef]
    unfold specAlg
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact hρA x
  have hσ : sigma (t * t') ht₁ ≫ ρ = sigma t ht := by
    unfold sigma
    rw [hρdef]
    unfold specAlg
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact toFrac_comp_toStage ht₁ hdvd
  refine ⟨t * t', ht₁, (cvXl Alb ρ hρ₁).hom ≫ (Over.pullback ρ).map u ≫ (cvYl J ρ hρ₂).inv, ?_, ?_⟩
  · haveI : IsMonHom (cvXl Alb ρ hρ₁).hom := cvIso_isMonHom _ _ _ _ Alb
    haveI : IsMonHom (cvYl J ρ hρ₂).hom := cvIso_isMonHom _ _ _ _ J
    infer_instance
  · have a1 : (cvYl J ρ hρ₂).inv.left ≫ fstLoc (t * t') J =
        pullback.fst ((Over.pullback (locMap t)).obj J).hom ρ ≫ fstLoc t J :=
      cvIso_inv_left_fst ρ (locMap t) (locMap (t * t')) hρ₂ J
    have a2 := (reassoc_of% (pullbackMap_left_fst (τ := ρ) u)) (fstLoc t J)
    have a3 := iota_comp_cv Alb t (t * t') ht ht₁ ρ hσ hρ₁
    have a4 : iota Alb (t * t') ht₁ ≫ (cvXl Alb ρ hρ₁).hom.left ≫
        ((Over.pullback ρ).map u).left ≫ (cvYl J ρ hρ₂).inv.left ≫ fstLoc (t * t') J =
        iota Alb t ht ≫ u.left ≫ fstLoc t J := by
      rw [a1]
      erw [a2]
      erw [← a3]
      simp only [Category.assoc]
      rfl
    show iota Alb (t * t') ht₁ ≫ ((cvXl Alb ρ hρ₁).hom.left ≫ ((Over.pullback ρ).map u).left ≫
      (cvYl J ρ hρ₂).inv.left) ≫ fstLoc (t * t') J = _
    simp only [Category.assoc]
    exact a4.trans hC

end Main

end KLOS.Descent.Spread

end
