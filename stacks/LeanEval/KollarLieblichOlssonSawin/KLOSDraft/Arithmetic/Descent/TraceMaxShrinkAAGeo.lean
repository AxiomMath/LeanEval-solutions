module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxShrinkAA
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceMaxShrinkAARing

set_option maxSynthPendingDepth 3

/-!
# Iterated localisation: the geometric part of `away_away`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

section D13
variable {S U : Type u} [CommRing S] [CommRing U] [Algebra k S] [Algebra k U]
  (σ : R →+* S) (τ : R →+* U) (ρ : S →ₐ[k] U) (hρ : ∀ x : R, ρ (σ x) = τ x)

theorem specMap_comp_spec (hρ : ∀ x : R, ρ (σ x) = τ x) :
    specMap ρ ≫ Spec.map (CommRingCat.ofHom σ) = Spec.map (CommRingCat.ofHom τ) := by
  unfold specMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact hρ x

end D13

section D13

variable (g c : R) (ρ : Localization.Away g →ₐ[k] Localization.Away c)
  (hρ : ∀ x : R, ρ (algebraMap R _ x) = algebraMap R _ x)

include hρ in
theorem specMap_comp_locMap : specMap ρ ≫ locMap g = locMap c :=
  specMap_comp_spec _ _ ρ hρ

/-- the comparison `Jloc c J ⟶ Jloc g J`. -/
def lift13 (hρ : ∀ x : R, ρ (algebraMap R _ x) = algebraMap R _ x) (J : Over (Spec (CommRingCat.of R))) :
    Limits.pullback J.hom (locMap c) ⟶ Limits.pullback J.hom (locMap g) :=
  pullback.lift (pullback.fst J.hom (locMap c)) (pullback.snd J.hom (locMap c) ≫ specMap ρ)
    (by
      have h1 := pullback.condition (f := J.hom) (g := locMap c)
      have h2 := specMap_comp_locMap g c ρ hρ
      simp only [Category.assoc, h2]
      exact h1)

@[reassoc (attr := simp)]
theorem lift13_fst (J : Over (Spec (CommRingCat.of R))) :
    lift13 g c ρ hρ J ≫ pullback.fst J.hom (locMap g) = pullback.fst J.hom (locMap c) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem lift13_snd (J : Over (Spec (CommRingCat.of R))) :
    lift13 g c ρ hρ J ≫ pullback.snd J.hom (locMap g) = pullback.snd J.hom (locMap c) ≫ specMap ρ :=
  pullback.lift_snd _ _ _

theorem lift13_isPullback (J : Over (Spec (CommRingCat.of R))) :
    IsPullback (lift13 g c ρ hρ J) (pullback.snd J.hom (locMap c)) (pullback.snd J.hom (locMap g))
      (specMap ρ) := by
  have h := IsPullback.of_right (h₁₁ := lift13 g c ρ hρ J) (h₁₂ := pullback.fst J.hom (locMap g))
    (h₂₁ := specMap ρ) (h₂₂ := locMap g) (v₁₁ := pullback.snd J.hom (locMap c))
    (v₁₂ := pullback.snd J.hom (locMap g)) (v₁₃ := J.hom)
    (by
      have := IsPullback.of_hasPullback J.hom (locMap c)
      rw [lift13_fst, specMap_comp_locMap g c ρ hρ]
      exact this)
    (by simp) (IsPullback.of_hasPullback J.hom (locMap g))
  exact h

theorem lift13_mul (J : Over (Spec (CommRingCat.of R))) [GrpObj J] :
    (μ[Jloc c J]).left ≫ lift13 g c ρ hρ J =
      pullback.map (Jloc c J).hom (Jloc c J).hom (Jloc g J).hom (Jloc g J).hom (lift13 g c ρ hρ J)
        (lift13 g c ρ hρ J) (specMap ρ) (lift13_isPullback g c ρ hρ J).w.symm
        (lift13_isPullback g c ρ hρ J).w.symm ≫ (μ[Jloc g J]).left := by
  refine mul_compat_of_fst' (locMap g) J (Jloc c J) (specMap ρ) (locMap c)
    (specMap_comp_locMap g c ρ hρ) (lift13 g c ρ hρ J) (lift13_snd g c ρ hρ J)
    (pullback.fst J.hom (locMap c)) (lift13_fst g c ρ hρ J) pullback.condition ?_
  exact pb_mul_fst (locMap c) J

/-- `D₁₃`: `Jloc c J ≅ ρ^* Jloc g J`. -/
def baseData13 (J : Over (Spec (CommRingCat.of R))) [GrpObj J] :
    BaseData ρ (Jloc g J) (Jloc c J) :=
  BaseData.ofLift ρ (Jloc g J) (Jloc c J) (lift13 g c ρ hρ J) (lift13_isPullback g c ρ hρ J)
    (lift13_mul g c ρ hρ J)

theorem baseData13_proj (J : Over (Spec (CommRingCat.of R))) [GrpObj J] :
    (baseData13 g c ρ hρ J).proj = lift13 g c ρ hρ J :=
  BaseData.ofLift_proj ..

end D13

section D32

variable (g : R) (g' : Localization.Away g) (c : R)
  (ε : Localization.Away c ≃ₐ[k] Localization.Away g')
  (hε : ∀ x : R, ε (algebraMap R _ x) = algebraMap (Localization.Away g) _ (algebraMap R _ x))

include hε in
theorem specMap_comp_locMap₂ :
    specMap ε.toAlgHom ≫ locMap c = locMap g' ≫ locMap g := by
  unfold specMap locMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact hε x

/-- the comparison `Jloc g' (Jloc g J) ⟶ Jloc c J`. -/
def lift32 (hε : ∀ x : R, ε (algebraMap R _ x) =
      algebraMap (Localization.Away g) _ (algebraMap R _ x)) (J : Over (Spec (CommRingCat.of R))) :
    Limits.pullback (pullback.snd J.hom (locMap g)) (locMap g') ⟶ Limits.pullback J.hom (locMap c) :=
  pullback.lift (pullback.fst _ (locMap g') ≫ pullback.fst J.hom (locMap g))
    (pullback.snd _ (locMap g') ≫ specMap ε.toAlgHom)
    (by
      have h1 := pullback.condition (f := J.hom) (g := locMap g)
      have h2 := pullback.condition (f := pullback.snd J.hom (locMap g)) (g := locMap g')
      have h3 := specMap_comp_locMap₂ g g' c ε hε
      rw [Category.assoc, h1, ← Category.assoc, h2]
      simp [h3])

@[reassoc (attr := simp)]
theorem lift32_fst (J : Over (Spec (CommRingCat.of R))) :
    lift32 g g' c ε hε J ≫ pullback.fst J.hom (locMap c) =
      pullback.fst _ (locMap g') ≫ pullback.fst J.hom (locMap g) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem lift32_snd (J : Over (Spec (CommRingCat.of R))) :
    lift32 g g' c ε hε J ≫ pullback.snd J.hom (locMap c) =
      pullback.snd _ (locMap g') ≫ specMap ε.toAlgHom :=
  pullback.lift_snd _ _ _

theorem lift32_isPullback (J : Over (Spec (CommRingCat.of R))) :
    IsPullback (lift32 g g' c ε hε J) (pullback.snd _ (locMap g'))
      (pullback.snd J.hom (locMap c)) (specMap ε.toAlgHom) := by
  have outer := IsPullback.paste_horiz
    (IsPullback.of_hasPullback (pullback.snd J.hom (locMap g)) (locMap g'))
    (IsPullback.of_hasPullback J.hom (locMap g))
  rw [← specMap_comp_locMap₂ g g' c ε hε] at outer
  refine IsPullback.of_right (h₁₁ := lift32 g g' c ε hε J) (h₁₂ := pullback.fst J.hom (locMap c))
    (h₂₁ := specMap ε.toAlgHom) (h₂₂ := locMap c) (v₁₁ := pullback.snd _ (locMap g'))
    (v₁₂ := pullback.snd J.hom (locMap c)) (v₁₃ := J.hom) ?_ (by simp)
    (IsPullback.of_hasPullback J.hom (locMap c))
  rw [lift32_fst]
  exact outer

section MapComp
variable {X Y Y' P : Scheme.{u}} (jh : P ⟶ X) (a : Y ⟶ X) (b : Y' ⟶ Y)

theorem map_comp_cond : (pullback.fst (pullback.snd jh a) b ≫ pullback.fst jh a) ≫ jh =
    pullback.snd (pullback.snd jh a) b ≫ b ≫ a := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]

theorem map_comp_map :
    pullback.map (pullback.snd (pullback.snd jh a) b) (pullback.snd (pullback.snd jh a) b)
        (pullback.snd jh a) (pullback.snd jh a) (pullback.fst (pullback.snd jh a) b)
        (pullback.fst (pullback.snd jh a) b) b pullback.condition.symm pullback.condition.symm ≫
      pullback.map (pullback.snd jh a) (pullback.snd jh a) jh jh (pullback.fst jh a)
        (pullback.fst jh a) a pullback.condition.symm pullback.condition.symm =
    pullback.map (pullback.snd (pullback.snd jh a) b) (pullback.snd (pullback.snd jh a) b) jh jh
      (pullback.fst (pullback.snd jh a) b ≫ pullback.fst jh a)
      (pullback.fst (pullback.snd jh a) b ≫ pullback.fst jh a) (b ≫ a)
      (map_comp_cond jh a b).symm (map_comp_cond jh a b).symm := by
  apply pullback.hom_ext
  · simp [pullback.map]
    all_goals (exact (pullback.lift_fst _ _ _).symm)
  · simp [pullback.map]
    all_goals (exact (pullback.lift_snd _ _ _).symm)

end MapComp

theorem lift32_mul (J : Over (Spec (CommRingCat.of R))) [GrpObj J] :
    (μ[Jloc g' (Jloc g J)]).left ≫ lift32 g g' c ε hε J =
      pullback.map (Jloc g' (Jloc g J)).hom (Jloc g' (Jloc g J)).hom (Jloc c J).hom (Jloc c J).hom
        (lift32 g g' c ε hε J) (lift32 g g' c ε hε J) (specMap ε.toAlgHom)
        (lift32_isPullback g g' c ε hε J).w.symm (lift32_isPullback g g' c ε hε J).w.symm ≫
        (μ[Jloc c J]).left := by
  have hst : specMap ε.toAlgHom ≫ locMap c = locMap g' ≫ locMap g :=
    specMap_comp_locMap₂ g g' c ε hε
  have hwt : (pullback.fst (pullback.snd J.hom (locMap g)) (locMap g') ≫
        pullback.fst J.hom (locMap g)) ≫ J.hom =
      pullback.snd (pullback.snd J.hom (locMap g)) (locMap g') ≫ (locMap g' ≫ locMap g) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc]
  refine mul_compat_of_fst' (locMap c) J (Jloc g' (Jloc g J)) (specMap ε.toAlgHom)
    (locMap g' ≫ locMap g) hst (lift32 g g' c ε hε J) (lift32_snd g g' c ε hε J)
    (pullback.fst (Jloc g J).hom (locMap g') ≫ pullback.fst J.hom (locMap g))
    (lift32_fst g g' c ε hε J) hwt ?_
  have h1 := pb_mul_fst (locMap g') (Jloc g J)
  have h2 := pb_mul_fst (locMap g) J
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun f => f ≫ pullback.fst J.hom (locMap g)) h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun f => _ ≫ f) h2).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine congrArg (fun f => f ≫ (μ[J]).left) ?_
  exact map_comp_map J.hom (locMap g) (locMap g')

/-- `D₃₂`: `Jloc g' (Jloc g J) ≅ ε^* Jloc c J`. -/
def baseData32 (J : Over (Spec (CommRingCat.of R))) [GrpObj J] :
    BaseData ε.toAlgHom (Jloc c J) (Jloc g' (Jloc g J)) :=
  BaseData.ofLift ε.toAlgHom (Jloc c J) (Jloc g' (Jloc g J)) (lift32 g g' c ε hε J)
    (lift32_isPullback g g' c ε hε J) (lift32_mul g g' c ε hε J)

theorem baseData32_proj (J : Over (Spec (CommRingCat.of R))) [GrpObj J] :
    (baseData32 g g' c ε hε J).proj = lift32 g g' c ε hε J :=
  BaseData.ofLift_proj ..

end D32

section Coh

variable (g : R) (g' : Localization.Away g) (c : R)
  (ε : Localization.Away c ≃ₐ[k] Localization.Away g')
  (ρ : Localization.Away g →ₐ[k] Localization.Away c)
  (hε : ∀ x : R, ε (algebraMap R _ x) = algebraMap (Localization.Away g) _ (algebraMap R _ x))
  (hρ : ∀ x : R, ρ (algebraMap R _ x) = algebraMap R _ x)
  (hcomp : ε.toAlgHom.comp ρ =
    IsScalarTower.toAlgHom k (Localization.Away g) (Localization.Away g'))

include hcomp in
theorem specMap_comp_specMap : specMap ε.toAlgHom ≫ specMap ρ = locMap g' := by
  unfold specMap locMap
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact AlgHom.congr_fun hcomp x

include hcomp in
theorem lift32_lift13 (J : Over (Spec (CommRingCat.of R))) :
    lift32 g g' c ε hε J ≫ lift13 g c ρ hρ J = pullback.fst (pullback.snd J.hom (locMap g)) (locMap g') := by
  apply pullback.hom_ext
  · simp
  · rw [Category.assoc, lift13_snd, lift32_snd_assoc, specMap_comp_specMap g g' c ε ρ hcomp,
      pullback.condition]

end Coh

end KLOS.Descent

end
