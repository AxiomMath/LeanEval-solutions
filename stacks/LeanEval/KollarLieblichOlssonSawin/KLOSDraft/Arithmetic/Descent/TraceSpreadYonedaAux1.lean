module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPair

set_option maxSynthPendingDepth 3

/-!
# (S0) Yoneda step, auxiliary: points of a base change `A ×_K Spec T`

For `i : K →+* T` and a group object `A` over `Spec K`, `A_T := (Over.pullback (Spec i)).obj A`.
A `Spec T`-point `Spec R ⟶ A_T` over `ω : T →+* R` is the same as an `R`-point of `A` over `ω ∘ i`
(`pullLift`, `pullProj`), compatibly with `PtsAt.map` and the group laws.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

section General

variable {L S : Type u} [CommRing L] [CommRing S] {T : Type u} [CommRing T] (i : L →+* T) (j : S →+* T)
  (J : Over (Spec (CommRingCat.of S))) [GrpObj J] (B' : Over (Spec (CommRingCat.of L))) [GrpObj B']

/-- `B' ×_L Spec T` as a scheme over `Spec T`. -/
abbrev BbcG : Over (Spec (CommRingCat.of T)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom i))).obj B'

/-- `J ×_S Spec T` as a scheme over `Spec T`. -/
abbrev JbcG : Over (Spec (CommRingCat.of T)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom j))).obj J

instance : GrpObj (BbcG i B') :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom i))).mapGrp.obj (.mk B')).grp
instance : GrpObj (JbcG j J) :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom j))).mapGrp.obj (.mk J)).grp

end General

section Pull

variable {K T R : Type u} [CommRing K] [CommRing T] [CommRing R] (i : K →+* T)
  (A : Over (Spec (CommRingCat.of K))) [GrpObj A]

theorem spec_comp_spec (ω : T →+* R) :
    Spec.map (CommRingCat.ofHom ω) ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.map (CommRingCat.ofHom (ω.comp i)) := by
  rw [← Spec.map_comp]; rfl

/-- The `R`-point of `A_T` over `ω` given by an `R`-point of `A` over `ω ∘ i`. -/
def pullLift (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ) (x : PtsAt A θ) :
    PtsAt (BbcG i A) ω :=
  Over.homMk (pullback.lift x.left (Spec.map (CommRingCat.ofHom ω)) (by
    rw [Over.w x, spec_comp_spec, hθ]; rfl)) (pullback.lift_snd _ _ _)

/-- The `R`-point of `A` over `ω ∘ i` underlying an `R`-point of `A_T` over `ω`. -/
def pullProj (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ) (z : PtsAt (BbcG i A) ω) :
    PtsAt A θ :=
  Over.homMk (z.left ≫ pullback.fst _ _) (by
    have h1 : z.left ≫ pullback.snd A.hom (Spec.map (CommRingCat.ofHom i)) =
      Spec.map (CommRingCat.ofHom ω) := Over.w z
    show (z.left ≫ pullback.fst _ _) ≫ A.hom = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, h1, spec_comp_spec, hθ]; rfl)

@[simp] theorem pullProj_pullLift (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ) (x : PtsAt A θ) :
    pullProj i A ω hθ (pullLift i A ω hθ x) = x := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

@[simp] theorem pullLift_pullProj (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ)
    (z : PtsAt (BbcG i A) ω) : pullLift i A ω hθ (pullProj i A ω hθ z) = z := by
  apply Over.OverMorphism.ext
  refine pullback.hom_ext (pullback.lift_fst _ _ _) ?_
  exact (pullback.lift_snd _ _ _).trans (Over.w z).symm

theorem pullLift_map {R' : Type u} [CommRing R'] (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ)
    (ρ : R →+* R') (ω' : T →+* R') (hω : ρ.comp ω = ω') (θ' : K →+* R') (hθ' : ω'.comp i = θ')
    (hρ : ρ.comp θ = θ') (x : PtsAt A θ) :
    pullLift i A ω' hθ' (PtsAt.map A ρ hρ x) = PtsAt.map (BbcG i A) ρ hω (pullLift i A ω hθ x) := by
  subst hθ hω hρ
  apply Over.OverMorphism.ext
  refine pullback.hom_ext ?_ ?_
  · simp only [pullLift, PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, ptsHom, Over.comp_left,
      Over.homMk_left, Category.assoc, pullback.lift_fst]
  · simp only [pullLift, PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, ptsHom, Over.comp_left,
      Over.homMk_left, Category.assoc, pullback.lift_snd, ← Spec.map_comp]
    rfl

theorem mul_bbc : MonObj.mul (X := BbcG i A) =
    Functor.LaxMonoidal.μ (Over.pullback (Spec.map (CommRingCat.ofHom i))) A A ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom i))).map MonObj.mul := rfl

theorem pullProj_mul (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ) (z w : PtsAt (BbcG i A) ω) :
    pullProj i A ω hθ (z * w) = pullProj i A ω hθ z * pullProj i A ω hθ w := by
  rw [Hom.mul_def, Hom.mul_def]
  apply Over.OverMorphism.ext
  rw [mul_bbc]
  simp only [pullProj, Over.comp_left, Over.homMk_left, Over.lift_left, Category.assoc]
  have e1 : ((Over.pullback (Spec.map (CommRingCat.ofHom i))).map (MonObj.mul (X := A))).left ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ (MonObj.mul (X := A)).left := pullback.lift_fst _ _ _
  rw [e1]
  have key : (lift z w).left ≫
      (Functor.LaxMonoidal.μ (Over.pullback (Spec.map (CommRingCat.ofHom i))) A A).left ≫
      pullback.fst _ _ = (lift (pullProj i A ω hθ z) (pullProj i A ω hθ w)).left := by
    have h1 := Over.μ_pullback_left_fst_fst (f := Spec.map (CommRingCat.ofHom i)) A A
    have h2 := Over.μ_pullback_left_fst_snd (f := Spec.map (CommRingCat.ofHom i)) A A
    apply pullback.hom_ext
    · have := congrArg (fun t => (lift z w).left ≫ t) h1
      simp only [Category.assoc] at this ⊢
      erw [this]; simp only [pullProj, Over.lift_left, Over.homMk_left]
      erw [pullback.lift_fst_assoc, pullback.lift_fst]
    · have := congrArg (fun t => (lift z w).left ≫ t) h2
      simp only [Category.assoc] at this ⊢
      erw [this]; simp only [pullProj, Over.lift_left, Over.homMk_left]
      erw [pullback.lift_snd_assoc, pullback.lift_snd]
  have key2 := congrArg (· ≫ (MonObj.mul (X := A)).left) key
  exact key2

theorem one_bbc : MonObj.one (X := BbcG i A) =
    Functor.LaxMonoidal.ε (Over.pullback (Spec.map (CommRingCat.ofHom i))) ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom i))).map MonObj.one := rfl

theorem pullProj_one (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ) :
    pullProj i A ω hθ 1 = 1 := by
  rw [Hom.one_def, Hom.one_def]
  apply Over.OverMorphism.ext
  rw [one_bbc]
  simp only [pullProj, Over.comp_left, Over.homMk_left, Category.assoc, Over.ε_pullback_left,
    Over.toUnit_left]
  have e1 : ((Over.pullback (Spec.map (CommRingCat.ofHom i))).map (MonObj.one (X := A))).left ≫
      pullback.fst A.hom (Spec.map (CommRingCat.ofHom i)) =
      pullback.fst (𝟙_ (Over (Spec (CommRingCat.of K)))).hom (Spec.map (CommRingCat.ofHom i)) ≫
        (MonObj.one (X := A)).left :=
    pullback.lift_fst (pullback.fst (𝟙_ (Over (Spec (CommRingCat.of K)))).hom
      (Spec.map (CommRingCat.ofHom i)) ≫ (MonObj.one (X := A)).left) _ _
  have e2 : inv (pullback.snd (𝟙 (Spec (CommRingCat.of K))) (Spec.map (CommRingCat.ofHom i))) ≫
      pullback.fst (𝟙 (Spec (CommRingCat.of K))) (Spec.map (CommRingCat.ofHom i)) =
      Spec.map (CommRingCat.ofHom i) := by
    rw [IsIso.inv_comp_eq]; simpa using pullback.condition (f := 𝟙 (Spec (CommRingCat.of K)))
      (g := Spec.map (CommRingCat.ofHom i))
  erw [e1]
  rw [← Category.assoc (inv _)]
  erw [e2]
  show (Spec.map (CommRingCat.ofHom ω) ≫ Spec.map (CommRingCat.ofHom i)) ≫ _ = _
  rw [spec_comp_spec, hθ]
  rfl

theorem pullProj_injective (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ) :
    Function.Injective (pullProj i A ω hθ) :=
  Function.LeftInverse.injective (g := pullLift i A ω hθ) fun z => pullLift_pullProj i A ω hθ z

theorem pullLift_one (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ) :
    pullLift i A ω hθ 1 = 1 := by
  apply pullProj_injective i A ω hθ
  rw [pullProj_pullLift, pullProj_one]

theorem pullLift_mul (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ) (x y : PtsAt A θ) :
    pullLift i A ω hθ (x * y) = pullLift i A ω hθ x * pullLift i A ω hθ y := by
  apply pullProj_injective i A ω hθ
  rw [pullProj_mul, pullProj_pullLift, pullProj_pullLift, pullProj_pullLift]

theorem pullProj_map {R' : Type u} [CommRing R'] (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ)
    (ρ : R →+* R') (ω' : T →+* R') (hω : ρ.comp ω = ω') (θ' : K →+* R') (hθ' : ω'.comp i = θ')
    (hρ : ρ.comp θ = θ') (z : PtsAt (BbcG i A) ω) :
    pullProj i A ω' hθ' (PtsAt.map (BbcG i A) ρ hω z) = PtsAt.map A ρ hρ (pullProj i A ω hθ z) := by
  conv_lhs => rw [← pullLift_pullProj i A ω hθ z]
  rw [← pullLift_map i A ω hθ ρ ω' hω θ' hθ' hρ, pullProj_pullLift]

end Pull

section Eval

variable {K S T R : Type u} [CommRing K] [CommRing S] [CommRing T] [CommRing R] (i : K →+* T)
  (j : S →+* T) (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
  (J : Over (Spec (CommRingCat.of S))) [GrpObj J]

/-- Evaluation of `σ : A_T ⟶ J_T` on the `R`-point of `A` over `ω ∘ i`, giving an `R`-point of `J`
over `ω ∘ j`. -/
def evalOmega (σ : BbcG i A ⟶ BbcG j J) (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ)
    {ψ : S →+* R} (hψ : ω.comp j = ψ) (x : PtsAt A θ) : PtsAt J ψ :=
  pullProj j J ω hψ (pullLift i A ω hθ x ≫ σ)

theorem evalOmega_mul (σ : BbcG i A ⟶ BbcG j J) [IsMonHom σ] (ω : T →+* R) {θ : K →+* R}
    (hθ : ω.comp i = θ) {ψ : S →+* R} (hψ : ω.comp j = ψ) (x y : PtsAt A θ) :
    evalOmega i j A J σ ω hθ hψ (x * y) =
      evalOmega i j A J σ ω hθ hψ x * evalOmega i j A J σ ω hθ hψ y := by
  simp only [evalOmega, pullLift_mul]
  rw [MonObj.mul_comp, pullProj_mul]

theorem evalOmega_one (σ : BbcG i A ⟶ BbcG j J) [IsMonHom σ] (ω : T →+* R) {θ : K →+* R}
    (hθ : ω.comp i = θ) {ψ : S →+* R} (hψ : ω.comp j = ψ) :
    evalOmega i j A J σ ω hθ hψ 1 = 1 := by
  rw [evalOmega, pullLift_one, MonObj.one_comp, pullProj_one]

theorem evalOmega_nat (σ : BbcG i A ⟶ BbcG j J) {R' : Type u} [CommRing R'] (ω : T →+* R)
    {θ : K →+* R} (hθ : ω.comp i = θ) {ψ : S →+* R} (hψ : ω.comp j = ψ) (ρ : R →+* R')
    (ω' : T →+* R') (hω : ρ.comp ω = ω') {θ' : K →+* R'} (hθ' : ω'.comp i = θ')
    {ψ' : S →+* R'} (hψ' : ω'.comp j = ψ') (hρθ : ρ.comp θ = θ') (hρψ : ρ.comp ψ = ψ')
    (x : PtsAt A θ) :
    evalOmega i j A J σ ω' hθ' hψ' (PtsAt.map A ρ hρθ x) =
      PtsAt.map J ρ hρψ (evalOmega i j A J σ ω hθ hψ x) := by
  unfold evalOmega
  rw [pullLift_map i A ω hθ ρ ω' hω θ' hθ' hρθ x]
  have : PtsAt.map (BbcG i A) ρ hω (pullLift i A ω hθ x) ≫ σ =
      PtsAt.map (BbcG j J) ρ hω (pullLift i A ω hθ x ≫ σ) := by
    simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Category.assoc]
  rw [this, pullProj_map j J ω hψ ρ ω' hω ψ' hψ' hρψ]

end Eval

end KLOS.Descent

end
