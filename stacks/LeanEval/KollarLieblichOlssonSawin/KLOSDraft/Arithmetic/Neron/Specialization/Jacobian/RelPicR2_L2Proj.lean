module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2Defs

set_option maxSynthPendingDepth 3

/-!
# L2 infrastructure: projections, base change and naturality of the classifying maps

For `X_R = T_R ×_R 𝒥_R = prodScheme c π 𝒥 R` we record the three projections `pT, pJ, pR`
(to `T`, to `𝒥`, to `Spec R`), the base-change map `prodMap φ : X_{R'} ⟶ X_R` for an
`A'`-algebra map `φ : R → R'` (which is a pullback square over `Spec φ`), and the naturality of
the classifying maps `cls_β` in `R`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L2

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)

section Proj

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  (c : Chart p f) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj 𝒥]
  (R : Type u) [CommRing R] [Algebra (Localization.Away f) R]

/-- `X_R ⟶ T`. -/
def pT : prodScheme c π 𝒥 R ⟶ T := pullback.fst _ _ ≫ pullback.fst _ _

/-- `𝒥_R ⟶ 𝒥`. -/
def jFst : (restrictGrpObj R 𝒥).left ⟶ 𝒥.left := pullback.fst 𝒥.hom (specAlg (Localization.Away f) R)

/-- `X_R ⟶ 𝒥`. -/
def pJ : prodScheme c π 𝒥 R ⟶ 𝒥.left := pullback.snd _ _ ≫ jFst 𝒥 R

/-- `X_R ⟶ Spec R`. -/
def pR : prodScheme c π 𝒥 R ⟶ Spec (CommRingCat.of R) := pullback.fst _ _ ≫ pullback.snd _ _

theorem pR_eq : pR c π 𝒥 R = pullback.snd _ _ ≫ (restrictGrpObj R 𝒥).hom := by
  unfold pR
  exact pullback.condition

theorem pT_comp : pT c π 𝒥 R ≫ π =
    pR c π 𝒥 R ≫ (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) R)) ≫ c.ι) := by
  unfold pT pR
  rw [Category.assoc, pullback.condition, ← Category.assoc, ← Category.assoc]

theorem jFst_comp : jFst 𝒥 R ≫ 𝒥.hom =
    (restrictGrpObj R 𝒥).hom ≫ specAlg (Localization.Away f) R := pullback.condition

theorem pJ_comp : pJ c π 𝒥 R ≫ 𝒥.hom = pR c π 𝒥 R ≫ specAlg (Localization.Away f) R := by
  unfold pJ
  rw [Category.assoc, jFst_comp, ← Category.assoc, ← pR_eq]

variable {c π 𝒥 R}

theorem prod_hom_ext {Z : Scheme.{u}} {x y : Z ⟶ prodScheme c π 𝒥 R}
    (h1 : x ≫ pT c π 𝒥 R = y ≫ pT c π 𝒥 R) (h2 : x ≫ pJ c π 𝒥 R = y ≫ pJ c π 𝒥 R)
    (h3 : x ≫ pR c π 𝒥 R = y ≫ pR c π 𝒥 R) : x = y := by
  unfold pT pJ pR at *
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans (h1.trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans (h3.trans (Category.assoc _ _ _).symm)
  · apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans (h2.trans (Category.assoc _ _ _).symm)
    · have h3' : x ≫ pullback.snd _ _ ≫ (restrictGrpObj R 𝒥).hom =
          y ≫ pullback.snd _ _ ≫ (restrictGrpObj R 𝒥).hom := by
        rw [← pR_eq]; exact h3
      exact (Category.assoc _ _ _).trans (h3'.trans (Category.assoc _ _ _).symm)

section Map

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  (c : Chart p f) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj 𝒥]
  {R R' : Type u} [CommRing R] [Algebra (Localization.Away f) R] [CommRing R']
  [Algebra (Localization.Away f) R'] (φ : R →+* R')
  (hφ : φ.comp (algebraMap (Localization.Away f) R) = algebraMap (Localization.Away f) R')

include hφ in
theorem spec_comp_alg :
    Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) R)) =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) R')) := by
  rw [← Spec.map_comp]; congr 1
  ext x; exact RingHom.congr_fun hφ x

/-- `T_{R'} ⟶ T_R`. -/
def relMap : relFibre c π (algebraMap (Localization.Away f) R') ⟶
    relFibre c π (algebraMap (Localization.Away f) R) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ)) (by
    rw [Category.assoc, ← Category.assoc (Spec.map _), spec_comp_alg φ hφ]
    exact pullback.condition)

/-- `𝒥_{R'} ⟶ 𝒥_R`. -/
def jMap : (restrictGrpObj R' 𝒥).left ⟶ (restrictGrpObj R 𝒥).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ)) (by
    have key : pullback.fst 𝒥.hom (specAlg (Localization.Away f) R') ≫ 𝒥.hom =
        pullback.snd 𝒥.hom (specAlg (Localization.Away f) R') ≫
          specAlg (Localization.Away f) R' := pullback.condition
    refine key.trans ?_
    have h2 : specAlg (Localization.Away f) R' =
        Spec.map (CommRingCat.ofHom φ) ≫ specAlg (Localization.Away f) R :=
      (spec_comp_alg φ hφ).symm
    exact (congrArg (fun m => pullback.snd 𝒥.hom (specAlg (Localization.Away f) R') ≫ m) h2).trans
      (Category.assoc _ _ _).symm)

theorem relMap_snd : relMap c π φ hφ ≫ relπ c π (algebraMap (Localization.Away f) R) =
    relπ c π (algebraMap (Localization.Away f) R') ≫ Spec.map (CommRingCat.ofHom φ) :=
  pullback.lift_snd _ _ _

theorem jMap_snd : jMap 𝒥 φ hφ ≫ (restrictGrpObj R 𝒥).hom =
    (restrictGrpObj R' 𝒥).hom ≫ Spec.map (CommRingCat.ofHom φ) :=
  pullback.lift_snd _ _ _

/-- The base change map `X_{R'} ⟶ X_R`. -/
def prodMap : prodScheme c π 𝒥 R' ⟶ prodScheme c π 𝒥 R :=
  pullback.lift (pullback.fst _ _ ≫ relMap c π φ hφ) (pullback.snd _ _ ≫ jMap 𝒥 φ hφ) (by
    rw [Category.assoc, Category.assoc, relMap_snd c π φ hφ, jMap_snd 𝒥 φ hφ,
      ← Category.assoc, ← Category.assoc, pullback.condition])

theorem prodMap_pT : prodMap c π 𝒥 φ hφ ≫ pT c π 𝒥 R = pT c π 𝒥 R' := by
  unfold prodMap pT
  rw [← Category.assoc, pullback.lift_fst, Category.assoc, relMap, pullback.lift_fst]

theorem jMap_fst : jMap 𝒥 φ hφ ≫ jFst 𝒥 R = jFst 𝒥 R' := pullback.lift_fst _ _ _

theorem prodMap_pJ : prodMap c π 𝒥 φ hφ ≫ pJ c π 𝒥 R = pJ c π 𝒥 R' := by
  unfold prodMap pJ
  rw [← Category.assoc, pullback.lift_snd, Category.assoc, jMap_fst 𝒥 φ hφ]

theorem prodMap_pR : prodMap c π 𝒥 φ hφ ≫ pR c π 𝒥 R =
    pR c π 𝒥 R' ≫ Spec.map (CommRingCat.ofHom φ) := by
  unfold prodMap pR
  rw [← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc, relMap_snd c π φ hφ]


section Lift

variable {Z : Scheme.{u}} (a : Z ⟶ prodScheme c π 𝒥 R) (b : Z ⟶ Spec (CommRingCat.of R'))
    (h : a ≫ pR c π 𝒥 R = b ≫ Spec.map (CommRingCat.ofHom φ))

include hφ h in
theorem liftRel_cond : (a ≫ pT c π 𝒥 R) ≫ π =
    b ≫ (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) R')) ≫ c.ι) := by
  have e : Spec.map (CommRingCat.ofHom φ) ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap (Localization.Away f) R)) ≫ c.ι) =
      Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away f) R')) ≫ c.ι := by
    rw [← Category.assoc, spec_comp_alg φ hφ]
  rw [Category.assoc, pT_comp, ← Category.assoc, h, Category.assoc, e]

include hφ h in
theorem liftJ_cond : (a ≫ pJ c π 𝒥 R) ≫ 𝒥.hom = b ≫ specAlg (Localization.Away f) R' := by
  have e : Spec.map (CommRingCat.ofHom φ) ≫ specAlg (Localization.Away f) R =
      specAlg (Localization.Away f) R' := spec_comp_alg φ hφ
  rw [Category.assoc, pJ_comp, ← Category.assoc, h, Category.assoc, e]

/-- The map into `T_{R'}`. -/
def liftRel : Z ⟶ relFibre c π (algebraMap (Localization.Away f) R') :=
  pullback.lift (a ≫ pT c π 𝒥 R) b (liftRel_cond c π 𝒥 φ hφ a b h)

/-- The map into `𝒥_{R'}`. -/
def liftJ : Z ⟶ (restrictGrpObj R' 𝒥).left :=
  pullback.lift (a ≫ pJ c π 𝒥 R) b (liftJ_cond c π 𝒥 φ hφ a b h)

/-- The map into `X_{R'}` from compatible data. -/
def prodLift : Z ⟶ prodScheme c π 𝒥 R' :=
  pullback.lift (liftRel c π 𝒥 φ hφ a b h) (liftJ c π 𝒥 φ hφ a b h)
    ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)

theorem prodLift_pT : prodLift c π 𝒥 φ hφ a b h ≫ pT c π 𝒥 R' = a ≫ pT c π 𝒥 R := by
  have e1 : prodLift c π 𝒥 φ hφ a b h ≫ pullback.fst _ _ = liftRel c π 𝒥 φ hφ a b h :=
    pullback.lift_fst _ _ _
  have e2 : liftRel c π 𝒥 φ hφ a b h ≫ pullback.fst π _ = a ≫ pT c π 𝒥 R :=
    pullback.lift_fst _ _ _
  change (prodLift c π 𝒥 φ hφ a b h ≫ pullback.fst _ _) ≫ pullback.fst _ _ = _
  rw [e1, e2]

theorem prodLift_pJ : prodLift c π 𝒥 φ hφ a b h ≫ pJ c π 𝒥 R' = a ≫ pJ c π 𝒥 R := by
  have e1 : prodLift c π 𝒥 φ hφ a b h ≫ pullback.snd _ _ = liftJ c π 𝒥 φ hφ a b h :=
    pullback.lift_snd _ _ _
  have e2 : liftJ c π 𝒥 φ hφ a b h ≫ jFst 𝒥 R' = a ≫ pJ c π 𝒥 R :=
    pullback.lift_fst _ _ _
  change (prodLift c π 𝒥 φ hφ a b h ≫ pullback.snd _ _) ≫ jFst 𝒥 R' = _
  rw [e1, e2]

theorem prodLift_pR : prodLift c π 𝒥 φ hφ a b h ≫ pR c π 𝒥 R' = b := by
  have e1 : prodLift c π 𝒥 φ hφ a b h ≫ pullback.fst _ _ = liftRel c π 𝒥 φ hφ a b h :=
    pullback.lift_fst _ _ _
  have e2 : liftRel c π 𝒥 φ hφ a b h ≫ pullback.snd π _ = b :=
    pullback.lift_snd _ _ _
  change (prodLift c π 𝒥 φ hφ a b h ≫ pullback.fst _ _) ≫ pullback.snd π _ = _
  rw [e1, e2]

end Lift

/-- **`X_{R'} = X_R ×_{Spec R} Spec R'`**: the base change map is a pullback square. -/
theorem prodMap_isPullback :
    IsPullback (prodMap c π 𝒥 φ hφ) (pR c π 𝒥 R') (pR c π 𝒥 R) (Spec.map (CommRingCat.ofHom φ)) :=
  IsPullback.of_isLimit' ⟨prodMap_pR c π 𝒥 φ hφ⟩
    (PullbackCone.IsLimit.mk _ (fun s => prodLift c π 𝒥 φ hφ s.fst s.snd s.condition)
      (fun s => prod_hom_ext
        (by rw [Category.assoc, prodMap_pT, prodLift_pT]) 
        (by rw [Category.assoc, prodMap_pJ, prodLift_pJ])
        (by rw [Category.assoc, prodMap_pR, ← Category.assoc, prodLift_pR]; exact s.condition.symm))
      (fun s => prodLift_pR c π 𝒥 φ hφ _ _ _)
      (fun s m h1 h2 => prod_hom_ext
        (by rw [prodLift_pT, ← h1, Category.assoc, prodMap_pT])
        (by rw [prodLift_pJ, ← h1, Category.assoc, prodMap_pJ])
        (by rw [prodLift_pR, h2])))

theorem prodMap_comp {R'' : Type u} [CommRing R''] [Algebra (Localization.Away f) R'']
    (φ' : R' →+* R'')
    (hφ' : φ'.comp (algebraMap (Localization.Away f) R') = algebraMap (Localization.Away f) R'') :
    prodMap c π 𝒥 φ' hφ' ≫ prodMap c π 𝒥 φ hφ =
      prodMap c π 𝒥 (φ'.comp φ) (by rw [RingHom.comp_assoc, hφ, hφ']) := by
  apply prod_hom_ext
  · rw [Category.assoc, prodMap_pT, prodMap_pT, prodMap_pT]
  · rw [Category.assoc, prodMap_pJ, prodMap_pJ, prodMap_pJ]
  · rw [Category.assoc, prodMap_pR, ← Category.assoc, prodMap_pR, prodMap_pR, Category.assoc,
      ← Spec.map_comp]
    rfl

theorem prodMap_congr {φ₁ φ₂ : R →+* R'} (e : φ₁ = φ₂) (h₁ : φ₁.comp (algebraMap (Localization.Away f) R) = algebraMap (Localization.Away f) R')
    (h₂ : φ₂.comp (algebraMap (Localization.Away f) R) = algebraMap (Localization.Away f) R') :
    prodMap c π 𝒥 φ₁ h₁ = prodMap c π 𝒥 φ₂ h₂ := by
  subst e; rfl

end Map

end Proj

end KLOS.Neron.Spec.R2.L2

end
