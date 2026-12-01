module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceRestrict

set_option maxSynthPendingDepth 3

/-!
# Group-scheme base data for shrinking the base (`A → A`)

Helper lemmas for the "maximal shrinking" step of the trace argument: multiplicativity of a map
into a pullback of group schemes is detected on the first projection, a map of group objects
preserving `μ` is a monoid homomorphism, and a pullback square of abelian schemes compatible with
multiplication yields a `BaseData`.

## Main results
* `KLOS.Descent.isMonHom_of_mul_hom` : a morphism of group objects preserving multiplication is a
  monoid homomorphism.
* `KLOS.Descent.mul_compat_of_fst` : multiplicativity of a map into a pullback is detected on the
  first projection.
* `KLOS.Descent.BaseData.ofLift` : build `BaseData` from the projection of a pullback square
  compatible with `μ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Descent

section Probe
variable {k : Type u} [Field k] {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] [Algebra k R₁]
  [Algebra k R₂]

example (ρ : R₁ →ₐ[k] R₂) (J₁ : Over (Spec (CommRingCat.of R₁))) [GrpObj J₁] :
    (inferInstance : GrpObj ((Over.pullback (specMap ρ)).obj J₁)) =
      ((Over.pullback (specMap ρ)).mapGrp.obj (.mk J₁)).grp := rfl

example (ρ : R₁ →ₐ[k] R₂) (J₁ : Over (Spec (CommRingCat.of R₁))) [GrpObj J₁] :
    (inferInstance : MonObj ((Over.pullback (specMap ρ)).obj J₁)) =
      ((Over.pullback (specMap ρ)).mapMon.obj (.mk J₁)).mon := rfl

end Probe

section Gen
variable {X Y : Scheme.{u}} (b : Y ⟶ X) (J : Over X) [GrpObj J]

theorem pb_mul_fst :
    (μ[(Over.pullback b).obj J]).left ≫ pullback.fst J.hom b =
      pullback.map (pullback.snd J.hom b) (pullback.snd J.hom b) J.hom J.hom
        (pullback.fst J.hom b) (pullback.fst J.hom b) b pullback.condition.symm pullback.condition.symm ≫ μ[J].left := by
  have h : (CategoryTheory.Functor.LaxMonoidal.μ (Over.pullback b) J J).left ≫ pullback.fst _ b =
      pullback.map (pullback.snd J.hom b) (pullback.snd J.hom b) J.hom J.hom
        (pullback.fst J.hom b) (pullback.fst J.hom b) b pullback.condition.symm
        pullback.condition.symm := by
    apply pullback.hom_ext
    · simpa using Over.μ_pullback_left_fst_fst (f := b) J J
    · simpa using Over.μ_pullback_left_fst_snd (f := b) J J
  change ((CategoryTheory.Functor.LaxMonoidal.μ (Over.pullback b) J J) ≫
    (Over.pullback b).map μ[J]).left ≫ _ = _
  simp [Over.comp_left, ← reassoc_of% h]
  all_goals (rw [pullback.lift_fst])

theorem pb_comp_fst_cond {X₂ : Scheme.{u}} {Z : Over X₂} {s : X₂ ⟶ Y} {t : X₂ ⟶ X} (hst : s ≫ b = t)
    (q : Z.left ⟶ pullback J.hom b) (hq : q ≫ pullback.snd J.hom b = Z.hom ≫ s) :
    (q ≫ pullback.fst J.hom b) ≫ J.hom = Z.hom ≫ t := by
  rw [Category.assoc, pullback.condition, ← Category.assoc, hq, Category.assoc, hst]

/-- Multiplicativity of a map into a pullback is detected by the first projection. -/
theorem mul_compat_of_fst {X₂ : Scheme.{u}} (Z : Over X₂) [GrpObj Z] (s : X₂ ⟶ Y) (t : X₂ ⟶ X)
    (hst : s ≫ b = t) (q : Z.left ⟶ pullback J.hom b) (hq : q ≫ pullback.snd J.hom b = Z.hom ≫ s)
    (hw : (μ[Z]).left ≫ (q ≫ pullback.fst J.hom b) =
      pullback.map Z.hom Z.hom J.hom J.hom (q ≫ pullback.fst J.hom b) (q ≫ pullback.fst J.hom b) t
        (pb_comp_fst_cond b J hst q hq).symm (pb_comp_fst_cond b J hst q hq).symm ≫ (μ[J]).left) :
    (μ[Z]).left ≫ q = pullback.map Z.hom Z.hom (pullback.snd J.hom b) (pullback.snd J.hom b) q q s
      hq.symm hq.symm ≫ (μ[(Over.pullback b).obj J]).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, pb_mul_fst, ← Category.assoc (pullback.map _ _ _ _ q q _ _ _),
      hw]
    have : pullback.map Z.hom Z.hom (pullback.snd J.hom b) (pullback.snd J.hom b) q q s
        hq.symm hq.symm ≫ pullback.map (pullback.snd J.hom b) (pullback.snd J.hom b) J.hom J.hom
        (pullback.fst J.hom b) (pullback.fst J.hom b) b pullback.condition.symm
        pullback.condition.symm = pullback.map Z.hom Z.hom J.hom J.hom (q ≫ pullback.fst J.hom b)
        (q ≫ pullback.fst J.hom b) t (pb_comp_fst_cond b J hst q hq).symm
        (pb_comp_fst_cond b J hst q hq).symm := by
      apply pullback.hom_ext <;> simp
    rw [this]
  · have h1 := Over.w (μ[Z])
    have h2 := Over.w (μ[(Over.pullback b).obj J])
    have h2' : (μ[(Over.pullback b).obj J]).left ≫ pullback.snd J.hom b =
        pullback.fst _ _ ≫ pullback.snd J.hom b := h2
    have e1 : (μ[Z]).left ≫ q ≫ pullback.snd J.hom b = (Z ⊗ Z).hom ≫ s := by
      rw [hq, ← Category.assoc, h1]
    simp only [Category.assoc]
    rw [e1, h2']
    simp [Over.tensorObj_hom, hq]

/-- Variant of `mul_compat_of_fst` with the first projection named `w`. -/
theorem mul_compat_of_fst' {X₂ : Scheme.{u}} (Z : Over X₂) [GrpObj Z] (s : X₂ ⟶ Y) (t : X₂ ⟶ X)
    (hst : s ≫ b = t) (q : Z.left ⟶ pullback J.hom b) (hq : q ≫ pullback.snd J.hom b = Z.hom ≫ s)
    (w : Z.left ⟶ J.left) (hqw : q ≫ pullback.fst J.hom b = w) (hwt : w ≫ J.hom = Z.hom ≫ t)
    (hw : (μ[Z]).left ≫ w = pullback.map Z.hom Z.hom J.hom J.hom w w t hwt.symm hwt.symm ≫
      (μ[J]).left) :
    (μ[Z]).left ≫ q = pullback.map Z.hom Z.hom (pullback.snd J.hom b) (pullback.snd J.hom b) q q s
      hq.symm hq.symm ≫ (μ[(Over.pullback b).obj J]).left := by
  subst hqw
  exact mul_compat_of_fst b J Z s t hst q hq hw

end Gen

section MonHom
open CartesianMonoidalCategory

/-- A morphism of group objects in a cartesian monoidal category preserving `μ` is a monoid hom. -/
theorem isMonHom_of_mul_hom {C : Type*} [Category* C] [CartesianMonoidalCategory C] {M N : C}
    [GrpObj M] [GrpObj N] (f : M ⟶ N) (h : μ[M] ≫ f = (f ⊗ₘ f) ≫ μ[N]) : IsMonHom f where
  mul_hom := h
  one_hom := by
    have h1 : (1 : 𝟙_ C ⟶ M) ≫ f = ((1 : 𝟙_ C ⟶ M) ≫ f) * ((1 : 𝟙_ C ⟶ M) ≫ f) := by
      conv_lhs => rw [← mul_one (1 : 𝟙_ C ⟶ M)]
      rw [Hom.mul_def, Hom.mul_def, Category.assoc, h, lift_map_assoc]
    have h2 : (1 : 𝟙_ C ⟶ M) ≫ f = 1 := by
      have := mul_left_cancel (a := (1 : 𝟙_ C ⟶ M) ≫ f) (b := (1 : 𝟙_ C ⟶ M) ≫ f) (c := 1)
        (by rw [mul_one]; exact h1.symm)
      exact this
    simpa [Hom.one_def] using h2

end MonHom

section Lift
variable {k : Type u} [Field k] {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂] [Algebra k R₁]
  [Algebra k R₂]

/-- The isomorphism `J₂ ≅ ρ^*J₁` of a pullback square. -/
def ofLiftIso (ρ : R₁ →ₐ[k] R₂) (J₁ : Over (Spec (CommRingCat.of R₁)))
    (J₂ : Over (Spec (CommRingCat.of R₂))) (p : J₂.left ⟶ J₁.left)
    (hpb : IsPullback p J₂.hom J₁.hom (specMap ρ)) : J₂ ≅ (Over.pullback (specMap ρ)).obj J₁ :=
  Over.isoMk hpb.isoPullback (by simp [Over.pullback])

@[reassoc (attr := simp)]
theorem ofLiftIso_hom_fst (ρ : R₁ →ₐ[k] R₂) (J₁ : Over (Spec (CommRingCat.of R₁)))
    (J₂ : Over (Spec (CommRingCat.of R₂))) (p : J₂.left ⟶ J₁.left)
    (hpb : IsPullback p J₂.hom J₁.hom (specMap ρ)) :
    (ofLiftIso ρ J₁ J₂ p hpb).hom.left ≫ pullback.fst J₁.hom (specMap ρ) = p := by
  simp [ofLiftIso]

/-- Build a `BaseData` from the projection `p : J₂ ⟶ J₁` of a pullback square compatible with `μ`. -/
def BaseData.ofLift (ρ : R₁ →ₐ[k] R₂) (J₁ : Over (Spec (CommRingCat.of R₁))) [GrpObj J₁]
    (J₂ : Over (Spec (CommRingCat.of R₂))) [GrpObj J₂] (p : J₂.left ⟶ J₁.left)
    (hpb : IsPullback p J₂.hom J₁.hom (specMap ρ))
    (hmul : (μ[J₂]).left ≫ p = pullback.map J₂.hom J₂.hom J₁.hom J₁.hom p p (specMap ρ)
      hpb.w.symm hpb.w.symm ≫ (μ[J₁]).left) :
    BaseData ρ J₁ J₂ where
  e := ofLiftIso ρ J₁ J₂ p hpb
  isMonHom := by
    apply isMonHom_of_mul_hom
    ext
    rw [Over.comp_left, Over.comp_left]
    apply pullback.hom_ext
    · conv_rhs => rw [Category.assoc, pb_mul_fst, ← Category.assoc]
      have h2 : (((ofLiftIso ρ J₁ J₂ p hpb).hom ⊗ₘ (ofLiftIso ρ J₁ J₂ p hpb).hom).left ≫
          pullback.map (pullback.snd J₁.hom (specMap ρ)) (pullback.snd J₁.hom (specMap ρ))
            J₁.hom J₁.hom (pullback.fst J₁.hom (specMap ρ)) (pullback.fst J₁.hom (specMap ρ))
            (specMap ρ) pullback.condition.symm pullback.condition.symm) =
          pullback.map J₂.hom J₂.hom J₁.hom J₁.hom p p (specMap ρ) hpb.w.symm hpb.w.symm := by
        apply pullback.hom_ext <;> simp
      rw [h2, ← hmul]
      simp
    · have h1 := Over.w (μ[J₂] ≫ (ofLiftIso ρ J₁ J₂ p hpb).hom)
      have h2 := Over.w (((ofLiftIso ρ J₁ J₂ p hpb).hom ⊗ₘ (ofLiftIso ρ J₁ J₂ p hpb).hom) ≫
        μ[(Over.pullback (specMap ρ)).obj J₁])
      simp only [Over.comp_left, Category.assoc] at h1 h2 ⊢
      exact h1.trans h2.symm

theorem BaseData.ofLift_proj (ρ : R₁ →ₐ[k] R₂) (J₁ : Over (Spec (CommRingCat.of R₁))) [GrpObj J₁]
    (J₂ : Over (Spec (CommRingCat.of R₂))) [GrpObj J₂] (p : J₂.left ⟶ J₁.left)
    (hpb : IsPullback p J₂.hom J₁.hom (specMap ρ))
    (hmul : (μ[J₂]).left ≫ p = pullback.map J₂.hom J₂.hom J₁.hom J₁.hom p p (specMap ρ)
      hpb.w.symm hpb.w.symm ≫ (μ[J₁]).left) :
    (BaseData.ofLift ρ J₁ J₂ p hpb hmul).proj = p := by
  simp [BaseData.proj, BaseData.ofLift]

end Lift
end KLOS.Descent
end
