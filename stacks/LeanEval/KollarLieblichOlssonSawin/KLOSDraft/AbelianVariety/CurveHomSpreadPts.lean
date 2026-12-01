module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.CurveHomSpreadDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.E2c.Diagram

set_option maxSynthPendingDepth 3

/-!
# Points and the spreading statement behind `KLOS.Descent.spread_hom`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.Descent.Spread

variable {k : Type u} [Field k]

theorem liftPt_left_fst {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    [Algebra A A'] [IsScalarTower k A A'] {X : Over (Spec (CommRingCat.of k))}
    (a : constPts X A') :
    (liftPt (A := A) a).left ≫ pullback.fst X.hom (specStruct k A) = a.left := by
  unfold liftPt
  simp [Adjunction.homEquiv_unit, prHom]
  all_goals (rw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst_assoc, Category.id_comp])

theorem liftPt_left_snd {A A' : Type u} [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
    [Algebra A A'] [IsScalarTower k A A'] {X : Over (Spec (CommRingCat.of k))}
    (a : constPts X A') :
    (liftPt (A := A) a).left ≫ pullback.snd X.hom (specStruct k A) =
      Spec.map (CommRingCat.ofHom (algebraMap A A')) := by
  unfold liftPt
  simp [Adjunction.homEquiv_unit, prHom]
  all_goals (rw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd])

section Generic

open KLOS.MordellWeil.Weak.Spreading.E2c

variable {A : Type u} [CommRing A] [Algebra k A] [IsDomain A]

/-- `Spec F ⟶ Spec A_f`. -/
def sigma (f : A) (hf : f ≠ 0) :
    Spec (CommRingCat.of (FractionRing A)) ⟶ Spec (CommRingCat.of (Localization.Away f)) :=
  Spec.map (CommRingCat.ofHom (toFrac (FractionRing A) hf))

theorem sigma_comp_locMap (f : A) (hf : f ≠ 0) : sigma f hf ≫ locMap f = genMap A := by
  unfold sigma locMap genMap
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp [toFrac_algebraMap]

theorem sigma_comp_specStruct (f : A) (hf : f ≠ 0) :
    sigma f hf ≫ specStruct k (Localization.Away f) = specStruct k (FractionRing A) := by
  unfold sigma specStruct
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp [IsScalarTower.algebraMap_apply k A (Localization.Away f), toFrac_algebraMap,
    ← IsScalarTower.algebraMap_apply k A (FractionRing A)]

/-- the canonical map `Alb × Spec F ⟶ Alb × Spec A_f`. -/
def iota (Alb : Over (Spec (CommRingCat.of k))) (f : A) (hf : f ≠ 0) :
    ((baseChangeFun k (FractionRing A)).obj Alb).left ⟶
      ((baseChangeFun k (Localization.Away f)).obj Alb).left :=
  pullback.lift (pullback.fst Alb.hom (specStruct k (FractionRing A)))
    (pullback.snd Alb.hom (specStruct k (FractionRing A)) ≫ sigma f hf) (by
      rw [Category.assoc, sigma_comp_specStruct]
      exact pullback.condition)

@[simp] theorem iota_fst (Alb : Over (Spec (CommRingCat.of k))) (f : A) (hf : f ≠ 0) :
    iota Alb f hf ≫ pullback.fst Alb.hom (specStruct k (Localization.Away f)) =
      pullback.fst Alb.hom (specStruct k (FractionRing A)) := by
  unfold iota; rw [pullback.lift_fst]

@[simp] theorem iota_snd (Alb : Over (Spec (CommRingCat.of k))) (f : A) (hf : f ≠ 0) :
    iota Alb f hf ≫ pullback.snd Alb.hom (specStruct k (Localization.Away f)) =
      pullback.snd Alb.hom (specStruct k (FractionRing A)) ≫ sigma f hf := by
  unfold iota; rw [pullback.lift_snd]

theorem isDominant_sigma (f : A) (hf : f ≠ 0) : IsDominant (sigma f hf) := by
  constructor
  change DenseRange (PrimeSpectrum.comap (toFrac (FractionRing A) hf))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  refine le_trans (le_of_eq ?_) bot_le
  rw [← RingHom.injective_iff_ker_eq_bot]
  unfold toFrac
  rw [IsLocalization.Away.lift, IsLocalization.lift_injective_iff]
  intro x y
  rw [IsLocalization.eq_iff_exists (Submonoid.powers f)]
  have hinj : Function.Injective (algebraMap A (FractionRing A)) :=
    IsFractionRing.injective A (FractionRing A)
  constructor
  · rintro ⟨⟨c, n, rfl⟩, hc⟩
    have : (f ^ n) * x = (f ^ n) * y := hc
    have := mul_left_cancel₀ (pow_ne_zero n hf) this
    rw [this]
  · intro h
    exact ⟨1, by rw [hinj h]⟩

theorem evalAt_left_fst {A₁ A' : Type u} [CommRing A₁] [Algebra k A₁] [CommRing A'] [Algebra k A']
    [Algebra A₁ A'] [IsScalarTower k A₁ A'] {X : Over (Spec (CommRingCat.of k))}
    {J : Over (Spec (CommRingCat.of A₁))} [GrpObj J]
    (ψ : (baseChangeFun k A₁).obj X ⟶ J) (a : constPts X A') :
    (evalAt ψ a).left = (liftPt (A := A₁) a).left ≫ ψ.left := rfl

theorem constPtsMap_left {X : Over (Spec (CommRingCat.of k))} {A₁ A₂ : Type u} [CommRing A₁]
    [Algebra k A₁] [CommRing A₂] [Algebra k A₂] (g : A₁ →ₐ[k] A₂) (a : constPts X A₁) :
    (constPtsMap g a).left = Spec.map (CommRingCat.ofHom g.toRingHom) ≫ a.left := rfl

/-- Sections of a separated `J` over `A_f` that agree over `F` agree, in the form needed for
`spread_hom`. -/
theorem spread_pts (J : Over (Spec (CommRingCat.of A))) [GrpObj J] [IsCommMonObj J]
    [IsAbelianScheme J] (Alb : Over (Spec (CommRingCat.of k))) [GrpObj Alb] [IsCommMonObj Alb]
    (lamF : (baseChangeFun k (FractionRing A)).obj Alb ⟶ Jgen J) (f : A) (hf : f ≠ 0)
    (lam : (baseChangeFun k (Localization.Away f)).obj Alb ⟶ Jloc f J)
    (hcore : iota Alb f hf ≫ lam.left ≫ fstLoc f J = lamF.left ≫ genFst J)
    (s : PtsAt J (algebraMap A A)) (x : constPts Alb k)
    (h : genRestrict J s = genPt J (evalAt (A := FractionRing A) (A' := FractionRing A) lamF
          (constPtsMap (Algebra.ofId k (FractionRing A)) x))) :
    restrictPt f J s = locPt f J (evalAt (A' := Localization.Away f) lam
          (constPtsMap (Algebra.ofId k (Localization.Away f)) x)) := by
  haveI : IsDomain (Localization.Away f) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  haveI := isDominant_sigma (A := A) f hf
  apply Over.OverMorphism.ext
  have hh := congrArg Over.Hom.left h
  set aF := constPtsMap (Algebra.ofId k (FractionRing A)) x with haF
  set af := constPtsMap (Algebra.ofId k (Localization.Away f)) x with haf
  have hptF : (liftPt (A := FractionRing A) aF).left ≫ pullback.snd Alb.hom
      (specStruct k (FractionRing A)) = 𝟙 _ := by
    rw [liftPt_left_snd]; simp
  have hptf : (liftPt (A := Localization.Away f) af).left ≫ pullback.snd Alb.hom
      (specStruct k (Localization.Away f)) = 𝟙 _ := by
    rw [liftPt_left_snd]; simp
  have haux : sigma f hf ≫ af.left = aF.left := by
    rw [haf, haF, constPtsMap_left, constPtsMap_left, ← Category.assoc]
    congr 1
    exact sigma_comp_specStruct f hf
  have hptEq : sigma f hf ≫ (liftPt (A := Localization.Away f) af).left =
      (liftPt (A := FractionRing A) aF).left ≫ iota Alb f hf := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, iota_fst, liftPt_left_fst, liftPt_left_fst, haux]
    · simp only [Category.assoc, iota_snd]
      rw [hptf, ← Category.assoc, hptF]
      simp
  have hL : (restrictPt f J s).left = locMap f ≫ s.left := rfl
  have hR : (locPt f J (evalAt (A' := Localization.Away f) lam af)).left =
      (liftPt (A := Localization.Away f) af).left ≫ lam.left ≫ fstLoc f J := rfl
  have hs := Over.w s
  have hlam := Over.w lam
  haveI : IsReduced (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))) :
      Over (Spec (CommRingCat.of A))).left := inferInstanceAs (IsReduced (Spec _))
  haveI : IsSeparated J.hom := inferInstance
  refine ext_of_isDominant_of_isSeparated J.hom ?_ (sigma f hf) ?_
  · have hsnd : ((baseChangeFun k (Localization.Away f)).obj Alb).hom =
        pullback.snd Alb.hom (specStruct k (Localization.Away f)) := rfl
    rw [hL, hR, Category.assoc, Category.assoc, Category.assoc, fstLoc_comp, reassoc_of% hlam,
      hsnd, reassoc_of% hptf, hs]
    simp [locMap]
  · rw [hL, hR, ← Category.assoc, ← Category.assoc, hptEq, Category.assoc, Category.assoc]
    have hh' : genMap A ≫ s.left = (liftPt (A := FractionRing A) aF).left ≫ lamF.left ≫ genFst J :=
      hh
    rw [← Category.assoc, sigma_comp_locMap, hh', hcore]

end Generic

end KLOS.Descent.Spread

end
