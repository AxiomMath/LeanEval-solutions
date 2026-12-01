module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorus
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorusLifts
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordKummerLifts
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.BaseChangeConstStalk
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ConstPullbackStalk
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.FibreCompBijective
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.SignTorsorCokernel
public import LeanEval.Chowla.ChowlaDraft.Etale.StalkCokernelImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.StalkwiseCriterion

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Stalks of `coordKummerMap`

The stalk computation `isIso_stalk_coordKummerMap`: in fibre coordinates, `(ρ_*Λ)_x = Λ^Z` for the
two lifts `Z` of `x` along `ρ`, `(π_*Λ)_{x} = Λ^Y` for the `(ℤ/2)^r`-torsor `Y` of lifts along
the squaring map, `coordSign i` permutes the components, and `coordKummerPre` becomes
`Φ f (y) = f(y ≫ q) - f(y ≫ q ≫ σ)`.  The sign-torsor algebra
(`SignTorsorCokernel.lean`) concludes.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaDraft.Pencil.SignTorsor.SignTorsorData

theorem equiv_factor_eq {A : Type*} [AddCommGroup A] {Y Z ι : Type*} [Fintype ι]
    (D : SignTorsorData Y Z ι) {Λ M : Type*} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (e : A ≃+ (Y → M)) (σ : A →+ A) (i : ι) (s : Equiv.Perm Y) (hs : D.s i = s)
    (hσ : ∀ a, e (σ a) = fun y => e a (s y)) (k : ℕ)
    (h : Λ) (hk : h = -(k : Λ)) (a : A) :
    e (-(k • a) - σ (-(k • a))) = D.factor h i (e a) := by
  subst hs
  rw [map_sub, hσ, map_neg, map_nsmul]
  funext y
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, factor_apply, hk]
  rw [smul_sub, neg_smul, neg_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

end ChowlaDraft.Pencil.SignTorsor.SignTorsorData

namespace ChowlaDraft.Pencil

open SignTorsor

section Torsor

variable {R : Type u} [CommRing R] {r : ℕ} {Ω : Type u} [Field Ω]
  (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r)))

/-- The lifts of `x` along the squaring map of the torus. -/
abbrev CoordLifts :=
  {y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r)) //
    y ≫ coordTorusSqHom R r = x}

/-- The lifts of `x` along the cover `ρ`. -/
abbrev CoordCoverLifts :=
  {z : Spec (CommRingCat.of Ω) ⟶
      Spec (CommRingCat.of (ChowlaDraft.QuadraticCover.Ring (coordKummerG R r))) //
    z ≫ coordKummerCover R r = x}

variable {x}

/-- The sign change `σ_i` acting on lifts. -/
def coordLiftsSign (i : Fin r) : Equiv.Perm (CoordLifts x) where
  toFun y := ⟨y.1 ≫ coordTorusSign R r i, by
    rw [Category.assoc, coordTorusSign_comp_sqHom, y.2]⟩
  invFun y := ⟨y.1 ≫ coordTorusSign R r i, by
    rw [Category.assoc, coordTorusSign_comp_sqHom, y.2]⟩
  left_inv y := Subtype.ext (by simp [coordTorusSign_comp_self])
  right_inv y := Subtype.ext (by simp [coordTorusSign_comp_self])

/-- The deck involution `σ` acting on lifts along `ρ`. -/
def coordCoverLiftsSigma : Equiv.Perm (CoordCoverLifts x) where
  toFun z := ⟨z.1 ≫ coordKummerSigma R r, by
    rw [Category.assoc, coordKummerSigma_comp_cover, z.2]⟩
  invFun z := ⟨z.1 ≫ coordKummerSigma R r, by
    rw [Category.assoc, coordKummerSigma_comp_cover, z.2]⟩
  left_inv z := Subtype.ext (by simp [coordKummerSigma_comp_self])
  right_inv z := Subtype.ext (by simp [coordKummerSigma_comp_self])

/-- `y ↦ y ≫ q`. -/
def coordLiftsQ (y : CoordLifts x) : CoordCoverLifts x :=
  ⟨y.1 ≫ coordKummerQ R r, coordKummerQ_lift y.2⟩

/-- **The sign torsor of lifts.** For `2` invertible and `Ω` algebraically closed, the lifts of `x`
along the squaring map (a `(ℤ/2)^r`-torsor) and the lifts along `ρ` form sign-torsor data. -/
def coordSignTorsorData [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : CoordLifts x) :
    SignTorsorData (CoordLifts x) (CoordCoverLifts x) (Fin r) where
  s := coordLiftsSign
  σ := coordCoverLiftsSigma
  q := coordLiftsQ
  y0 := y0
  z0 := coordLiftsQ y0
  s_s i y := Subtype.ext (by
    show (y.1 ≫ coordTorusSign R r i) ≫ coordTorusSign R r i = y.1
    simp [coordTorusSign_comp_self])
  s_comm i j y := Subtype.ext (by
    show (y.1 ≫ coordTorusSign R r j) ≫ coordTorusSign R r i =
      (y.1 ≫ coordTorusSign R r i) ≫ coordTorusSign R r j
    simp only [Category.assoc, coordTorusSign_comm R r i j])
  gen S h0 hS y := by
    classical
    let mk : (Fin r → ZMod 2) → CoordLifts x := fun v =>
      ⟨y0.1 ≫ coordTorusSignVec R r v, by
        rw [Category.assoc, coordTorusSignVec_comp_sqHom, y0.2]⟩
    have hmk0 : mk 0 = y0 := Subtype.ext (by
      show y0.1 ≫ coordTorusSignVec R r 0 = y0.1
      rw [coordTorusSignVec_zero, Category.comp_id])
    have hstep : ∀ (i : Fin r) (v : Fin r → ZMod 2),
        coordLiftsSign i (mk v) = mk (v + Pi.single i 1) := fun i v => Subtype.ext (by
      show (y0.1 ≫ coordTorusSignVec R r v) ≫ coordTorusSign R r i =
        y0.1 ≫ coordTorusSignVec R r (v + Pi.single i 1)
      rw [Category.assoc, ← coordTorusSignVec_comp]; rfl)
    have hall : ∀ (v : Fin r → ZMod 2) (t : Finset (Fin r)),
        mk (∑ i ∈ t, Pi.single i (v i)) ∈ S := by
      intro v t
      induction t using Finset.induction_on with
      | empty => simpa [hmk0] using h0
      | insert i t hi ih =>
        rw [Finset.sum_insert hi]
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (v i) with h | h
        · rw [h]; simpa using ih
        · rw [h, add_comm]
          have := hS i _ ih
          rw [hstep] at this
          exact this
    obtain ⟨v, hv⟩ := (coordTorusSqHom_lifts_bijective h2 x y0.1 y0.2).2 y
    have : y = mk v := hv.symm
    rw [this]
    have h := hall v Finset.univ
    rwa [Finset.univ_sum_single] at h
  σ_σ z := Subtype.ext (by
    show (z.1 ≫ coordKummerSigma R r) ≫ coordKummerSigma R r = z.1
    simp [coordKummerSigma_comp_self])
  z_ne := by
    intro h
    exact coordKummer_lifts_ne h2 y0.1 (congrArg Subtype.val h)
  z_cases z := by
    rcases (coordKummer_lifts_iff h2 y0.2 z.1).1 z.2 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext (h.trans (Category.assoc _ _ _).symm))
  q_s i y := Subtype.ext (by
    show (y.1 ≫ coordTorusSign R r i) ≫ coordKummerQ R r = (y.1 ≫ coordKummerQ R r) ≫ coordKummerSigma R r
    rw [Category.assoc, coordTorusSign_comp_coordKummerQ, Category.assoc])

end Torsor

section Coordinates

/-- Application of a composite of morphisms of abelian groups. -/
theorem comp_hom_apply {X Y Z : AddCommGrpCat.{u + 1}} (f : X ⟶ Y) (g : Y ⟶ Z) (b : X) :
    (f ≫ g).hom b = g.hom (f.hom b) := rfl

/-- Reindexing a bijective family of components along a bijection and composing with bijective
component maps. -/
theorem bijective_comp_reindex {S T B M : Type*} {G : T → Type*} (φ : S → T)
    (hφ : Function.Bijective φ) (e : ∀ s, G (φ s) → M) (he : ∀ s, Function.Bijective (e s))
    (F : B → ∀ t, G t) (hF : Function.Bijective F) (C : B → S → M)
    (hC : ∀ b s, C b s = e s (F b (φ s))) : Function.Bijective C := by
  refine ⟨fun b b' h => hF.1 (funext fun t => ?_), fun Fm => ?_⟩
  · obtain ⟨s, rfl⟩ := hφ.2 t
    exact (he s).1 ((hC b s).symm.trans ((congrFun h s).trans (hC b' s)))
  · let φe := Equiv.ofBijective φ hφ
    obtain ⟨b, hb⟩ := hF.2 (Equiv.piCongrLeft G φe (fun s => (Equiv.ofBijective _ (he s)).symm (Fm s)))
    refine ⟨b, funext fun s => ?_⟩
    have := congrFun hb (φ s)
    have h2 : Equiv.piCongrLeft G φe (fun s => (Equiv.ofBijective _ (he s)).symm (Fm s)) (φe s) =
        (Equiv.ofBijective _ (he s)).symm (Fm s) := Equiv.piCongrLeft_apply_apply _ _ _ s
    rw [hC]
    have h3 : F b (φ s) = (Equiv.ofBijective _ (he s)).symm (Fm s) := this.trans h2
    rw [h3]
    exact (Equiv.ofBijective _ (he s)).apply_symm_apply (Fm s)

variable (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r)))

/-- The underlying abelian sheaf of `ρ⁻¹ Λ`. -/
abbrev coordKummerK : Sheaf (Spec (CommRingCat.of
    (ChowlaDraft.QuadraticCover.Ring (coordKummerG R r)))).smallEtaleTopology Ab.{u + 1} :=
  (etaleModuleForgetAb (ZMod ℓ) _).obj ((etaleModuleInverseImage (ZMod ℓ) (coordKummerCover R r)).obj
    (coordKummerConst R r ℓ))

/-- The stalk at `x` of `ρ_* ρ⁻¹ Λ`. -/
abbrev coordStalkB : AddCommGrpCat.{u + 1} :=
  (smallEtaleStalkAb x).obj ((smallEtalePushforwardAb (coordKummerCover R r)).obj (coordKummerK R r ℓ))

/-- The `z`-component of `(ρ_* ρ⁻¹ Λ)_x`, `z` a lift of `x` along `ρ`. -/
def coordCompB (z : CoordCoverLifts x) : coordStalkB R r ℓ x ⟶ zmodAb ℓ :=
  fibreComp (coordKummerCover R r) z.1 z.2 (coordKummerK R r ℓ) ≫
    (smallEtaleStalkAb z.1).map (forgetInvImageIso ℓ (coordKummerCover R r)).hom ≫
    (constStalkIso z.1 (zmodAb ℓ)).hom

theorem coordCompB_apply (z : CoordCoverLifts x) (b : coordStalkB R r ℓ x) :
    (coordCompB R r ℓ x z).hom b = (constStalkIso z.1 (zmodAb ℓ)).hom.hom
      (((smallEtaleStalkAb z.1).map (forgetInvImageIso ℓ (coordKummerCover R r)).hom).hom
      ((fibreComp (coordKummerCover R r) z.1 z.2 (coordKummerK R r ℓ)).hom b)) := rfl

theorem coordCompB_bijective :
    Function.Bijective (fun (b : coordStalkB R r ℓ x) (z : CoordCoverLifts x) =>
      (coordCompB R r ℓ x z).hom b) :=
  bijective_comp_reindex (G := fun t : CoordCoverLifts x =>
        ((smallEtaleStalkAb t.1).obj (coordKummerK R r ℓ) : Type (u + 1))) id Function.bijective_id
    (fun z => (constStalkIso z.1 (zmodAb ℓ)).hom.hom ∘
      ((smallEtaleStalkAb z.1).map (forgetInvImageIso ℓ (coordKummerCover R r)).hom).hom)
    (fun z => (ConcreteCategory.bijective_of_isIso (constStalkIso z.1 (zmodAb ℓ)).hom).comp
      (ConcreteCategory.bijective_of_isIso
        ((smallEtaleStalkAb z.1).map (forgetInvImageIso ℓ (coordKummerCover R r)).hom)))
    (fun (a : coordStalkB R r ℓ x) (t : CoordCoverLifts x) =>
      (fibreComp (coordKummerCover R r) t.1 t.2 (coordKummerK R r ℓ)).hom a)
    (bijective_fibreComp (coordKummerCover R r) (coordKummerK R r ℓ) (x := x)) _
    (fun b z => coordCompB_apply R r ℓ x z b)

/-- `(ρ_* ρ⁻¹ Λ)_x ≃ Λ^Z`. -/
def coordPhiB : coordStalkB R r ℓ x ≃+ (CoordCoverLifts x → ULift (ZMod ℓ)) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun b z => (coordCompB R r ℓ x z).hom b)
    (fun a b => by funext z; exact map_add _ _ _)) (coordCompB_bijective R r ℓ x)

lemma coordLiftsJ_comp (y : CoordLifts x) :
    (y.1 ≫ coordTorusJ R r) ≫ coordSquare R r = x ≫ coordTorusJ R r := by
  rw [Category.assoc, ← coordKummer_square, ← Category.assoc, y.2]

/-- The lifts of `x ≫ J` along `π` (the squaring map of `𝔸^r`). -/
abbrev CoordALifts :=
  {w : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)) //
    w ≫ coordSquare R r = x ≫ coordTorusJ R r}

/-- Lifts of `x` along the squaring map of the torus correspond to the lifts of `x ≫ J` along
the squaring map of `𝔸^r`. -/
def coordLiftsJ (y : CoordLifts x) : CoordALifts R r x := ⟨y.1 ≫ coordTorusJ R r, coordLiftsJ_comp R r x y⟩

theorem coordLiftsJ_bijective : Function.Bijective (coordLiftsJ R r x) := by
  haveI : Mono (coordTorusJ R r) := inferInstance
  refine ⟨fun y y' h => Subtype.ext ((cancel_mono (coordTorusJ R r)).1 (congrArg Subtype.val h)), ?_⟩
  rintro ⟨w, hw⟩
  refine ⟨⟨(coordKummer_isPullback R r).lift x w hw.symm, (coordKummer_isPullback R r).lift_fst _ _ _⟩,
    Subtype.ext ((coordKummer_isPullback R r).lift_snd _ _ _)⟩

/-- The stalk at `x ≫ J` of `π_* Λ`. -/
abbrev coordStalkE : AddCommGrpCat.{u + 1} :=
  (smallEtaleStalkAb (x ≫ coordTorusJ R r)).obj (coordPushConst R r ℓ)

/-- The `y`-component of `(π_* Λ)_{x ≫ J}`, `y` a lift of `x` along squaring of the torus. -/
def coordCompE (y : CoordLifts x) : coordStalkE R r ℓ x ⟶ zmodAb ℓ :=
  fibreComp (coordSquare R r) (coordLiftsJ R r x y).1 (coordLiftsJ R r x y).2
    (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)) ≫
    (constStalkIso (coordLiftsJ R r x y).1 (zmodAb ℓ)).hom

theorem coordCompE_eq (y : CoordLifts x) : coordCompE R r ℓ x y =
    fibreComp (coordSquare R r) (coordLiftsJ R r x y).1 (coordLiftsJ R r x y).2
    (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)) ≫
    (constStalkIso (coordLiftsJ R r x y).1 (zmodAb ℓ)).hom := rfl

theorem coordCompE_eq' (y : CoordLifts x) : coordCompE R r ℓ x y =
    fibreComp (coordSquare R r) (y.1 ≫ coordTorusJ R r) (coordLiftsJ_comp R r x y)
    (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)) ≫
    (constStalkIso (y.1 ≫ coordTorusJ R r) (zmodAb ℓ)).hom := rfl

theorem coordCompE_apply2 (y : CoordLifts x) (b : coordStalkE R r ℓ x) :
    (fibreComp (coordSquare R r) (coordLiftsJ R r x y).1 (coordLiftsJ R r x y).2
    (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)) ≫
    (constStalkIso (coordLiftsJ R r x y).1 (zmodAb ℓ)).hom).hom b = (constStalkIso (coordLiftsJ R r x y).1 (zmodAb ℓ)).hom.hom
      ((fibreComp (coordSquare R r) (coordLiftsJ R r x y).1 (coordLiftsJ R r x y).2
        (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))).hom b) := rfl

theorem coordCompE_apply (y : CoordLifts x) (b : coordStalkE R r ℓ x) :
    (coordCompE R r ℓ x y).hom b = (constStalkIso (coordLiftsJ R r x y).1 (zmodAb ℓ)).hom.hom
      ((fibreComp (coordSquare R r) (coordLiftsJ R r x y).1 (coordLiftsJ R r x y).2
        (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))).hom b) := by
  rw [coordCompE_eq]; exact coordCompE_apply2 R r ℓ x y b

theorem coordCompE_bijective :
    Function.Bijective (fun (b : coordStalkE R r ℓ x) (y : CoordLifts x) => (coordCompE R r ℓ x y).hom b) := by
  haveI : IsFinite (coordSquare R r) := isFinite_coordSquare R r
  exact bijective_comp_reindex (G := fun t : CoordALifts R r x =>
      ((smallEtaleStalkAb t.1).obj (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
        (zmodAb ℓ)) : Type (u + 1)))
    (coordLiftsJ R r x) (coordLiftsJ_bijective R r x)
    (fun y => (constStalkIso (coordLiftsJ R r x y).1 (zmodAb ℓ)).hom.hom)
    (fun y => ConcreteCategory.bijective_of_isIso (constStalkIso (coordLiftsJ R r x y).1
      (zmodAb ℓ)).hom)
    (fun (a : coordStalkE R r ℓ x) (t : CoordALifts R r x) => (fibreComp (coordSquare R r) t.1 t.2
      (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))).hom a)
    (bijective_fibreComp (coordSquare R r) (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
          (zmodAb ℓ)) (x := x ≫ coordTorusJ R r)) _
    (fun b y => coordCompE_apply R r ℓ x y b)

/-- `(π_* Λ)_{x ≫ J} ≃ Λ^Y`. -/
def coordPsiE : coordStalkE R r ℓ x ≃+ (CoordLifts x → ULift (ZMod ℓ)) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun b y => (coordCompE R r ℓ x y).hom b)
    (fun a b => by funext z; exact map_add _ _ _)) (coordCompE_bijective R r ℓ x)

/-- The stalk at `x` of the (forgotten) unit `Λ ⟶ ρ_* ρ⁻¹ Λ`. -/
abbrev coordStalkUnit :
    (smallEtaleStalkAb x).obj ((etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r)))).obj
      (coordKummerConst R r ℓ)) ⟶ coordStalkB R r ℓ x :=
  (smallEtaleStalkAb x).map ((etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r)))).map
    (coordKummerUnit R r ℓ))

/-- The identification of the stalk of the constant sheaf `Λ` at `x` with `Λ`. -/
def coordStalkConst : (smallEtaleStalkAb x).obj ((etaleModuleForgetAb (ZMod ℓ)
      (Spec (CommRingCat.of (coordTorus R r)))).obj (coordKummerConst R r ℓ)) ≅ zmodAb ℓ :=
  (smallEtaleStalkAb x).mapIso (forgetConstIso ℓ _) ≪≫ constStalkIso x (zmodAb ℓ)

theorem coordStalkUnit_comp_coordCompB (z : CoordCoverLifts x) :
    coordStalkUnit R r ℓ x ≫ coordCompB R r ℓ x z = (coordStalkConst R r ℓ x).hom := by
  obtain ⟨z, hz⟩ := z
  subst hz
  have h := stalk_forget_unit_comp_fibreComp_forgetInvImageIso ℓ (coordKummerCover R r) z
  unfold coordCompB coordStalkUnit coordStalkConst
  erw [← Category.assoc, ← Category.assoc, h, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- The sheaf-level core of `coordKummerPre`, before projecting onto the image of `e`. -/
def coordPreCore : (smallEtalePushforwardAb (coordKummerCover R r)).obj (coordKummerK R r ℓ) ⟶
    (smallEtalePullbackAb (coordTorusJ R r)).obj ((smallEtalePushforwardAb (coordSquare R r)).obj
      (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))) :=
  (smallEtalePushforwardAb (coordKummerCover R r)).map (forgetInvImageIso ℓ (coordKummerCover R r)).hom ≫
    pushConstSub (coordKummerQ R r) (coordKummerQ R r ≫ coordKummerSigma R r) (coordKummerCover R r)
        (coordTorusSqHom R r) (coordKummerQ_comp_cover R r) (coordTorusSqHom_eq_comp_sigma R r)
        (zmodAb ℓ) ≫
    coordBaseChangeInv R r ℓ

theorem coordKummerPre_eq (hℓ2 : ℓ ≠ 2) :
    coordKummerPre R r ℓ hℓ2 = coordPreCore R r ℓ ≫
      (smallEtalePullbackAb (coordTorusJ R r)).map (Abelian.factorThruImage (coordIdem R r ℓ hℓ2)) := by
  unfold coordKummerPre coordPreCore
  simp only [Category.assoc]
  rfl

/-- The stalk at `x` of `coordPreCore`, followed by the stalk-of-pullback identification. -/
def coordStalkQ : coordStalkB R r ℓ x ⟶ coordStalkE R r ℓ x :=
  (smallEtaleStalkAb x).map (coordPreCore R r ℓ) ≫ (smallEtaleStalkPullbackAbIso (coordTorusJ R r) x).hom.app
    ((smallEtalePushforwardAb (coordSquare R r)).obj
      (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)))

theorem coordStalkQ_comp_coordCompE (y : CoordLifts x) :
    coordStalkQ R r ℓ x ≫ coordCompE R r ℓ x y =
      coordCompB R r ℓ x (coordLiftsQ y) - coordCompB R r ℓ x (coordCoverLiftsSigma (coordLiftsQ y)) := by
  have A := stalk_coordBaseChangeInv_comp_fibreComp R r ℓ y.1 y.2 (coordLiftsJ_comp R r x y)
  have B := stalk_pushConstSub_comp_fibreComp (coordKummerQ R r) (coordKummerQ R r ≫ coordKummerSigma R r)
    (coordKummerCover R r) (coordTorusSqHom R r) (coordKummerQ_comp_cover R r)
    (coordTorusSqHom_eq_comp_sigma R r) (zmodAb ℓ) y.1 y.2 (coordKummerQ_lift y.2)
    (by rw [Category.assoc, ← coordTorusSqHom_eq_comp_sigma R r]; exact y.2)
  have C1 := fibreComp_naturality (coordKummerCover R r) (x := x) (y.1 ≫ coordKummerQ R r)
    (coordKummerQ_lift y.2) (forgetInvImageIso ℓ (coordKummerCover R r)).hom
  have C2 := fibreComp_naturality (coordKummerCover R r) (x := x) (y.1 ≫ coordKummerQ R r ≫ coordKummerSigma R r)
    (by rw [Category.assoc, ← coordTorusSqHom_eq_comp_sigma R r]; exact y.2)
    (forgetInvImageIso ℓ (coordKummerCover R r)).hom
  unfold coordStalkQ coordCompB
  rw [coordCompE_eq']
  simp only [coordPreCore, Functor.map_comp, Category.assoc]
  erw [reassoc_of% A]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% B]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [reassoc_of% C1, reassoc_of% C2]
  rfl

/-- The deck action permutes the fibre components (general form, with the lift `y ≫ σ` written as
any `y₂` equal to it). -/
theorem stalk_deckAct_comp_fibreComp' {X Y : Scheme.{u}} (f : X ⟶ Y) (σ : X ⟶ X) (h : σ ≫ f = f)
    (M : AddCommGrpCat.{u + 1}) {x : Spec (.of Ω) ⟶ Y} (y y₂ : Spec (.of Ω) ⟶ X) (hy : y ≫ f = x)
    (e : y ≫ σ = y₂) (hy₂ : y₂ ≫ f = x) :
    (smallEtaleStalkAb x).map (deckAct f σ h M) ≫ fibreComp f y hy (constAb X M) =
      fibreComp f y₂ hy₂ (constAb X M) ≫ (constStalkIso y₂ M).hom ≫ (constStalkIso y M).inv := by
  subst e
  exact stalk_deckAct_comp_fibreComp f σ h M y hy hy₂

theorem coordLiftsSign_comp_J (i : Fin r) (y : CoordLifts x) :
    (y.1 ≫ coordTorusJ R r) ≫ signChange R r i = (y.1 ≫ coordTorusSign R r i) ≫ coordTorusJ R r := by
  rw [Category.assoc, Category.assoc, coordTorusSign_comp_J]

theorem coordSign_stalk_comp_coordCompE (i : Fin r) (y : CoordLifts x) :
    (smallEtaleStalkAb (x ≫ coordTorusJ R r)).map (coordSign R r ℓ i) ≫ coordCompE R r ℓ x y =
      coordCompE R r ℓ x (coordLiftsSign i y) := by
  have A := stalk_deckAct_comp_fibreComp' (coordSquare R r) (signChange R r i)
    (signChange_comp_coordSquare R r i) (zmodAb ℓ) (x := x ≫ coordTorusJ R r) (y.1 ≫ coordTorusJ R r)
    ((y.1 ≫ coordTorusSign R r i) ≫ coordTorusJ R r) (coordLiftsJ_comp R r x y)
    (coordLiftsSign_comp_J R r x i y) (coordLiftsJ_comp R r x (coordLiftsSign i y))
  rw [coordCompE_eq', coordCompE_eq']
  unfold coordSign
  erw [reassoc_of% A]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rfl

theorem coordPsiE_apply (a : coordStalkE R r ℓ x) (y : CoordLifts x) :
    coordPsiE R r ℓ x a y = (coordCompE R r ℓ x y).hom a := rfl

theorem coordPhiB_apply (b : coordStalkB R r ℓ x) (z : CoordCoverLifts x) :
    coordPhiB R r ℓ x b z = (coordCompB R r ℓ x z).hom b := rfl

/-- The stalk of `s_i` on `(π_* Λ)_{x ≫ J}`. -/
def coordSignE (i : Fin r) : coordStalkE R r ℓ x ⟶ coordStalkE R r ℓ x :=
  (smallEtaleStalkAb (x ≫ coordTorusJ R r)).map (coordSign R r ℓ i)

theorem coordSignE_comp_coordCompE (i : Fin r) (y : CoordLifts x) :
    coordSignE R r ℓ x i ≫ coordCompE R r ℓ x y = coordCompE R r ℓ x (coordLiftsSign i y) :=
  coordSign_stalk_comp_coordCompE R r ℓ x i y

theorem coordCompE_sign_apply (i : Fin r) (y : CoordLifts x) (a : coordStalkE R r ℓ x) :
    (coordCompE R r ℓ x y).hom ((coordSignE R r ℓ x i).hom a) =
      (coordCompE R r ℓ x (coordLiftsSign i y)).hom a :=
  (comp_hom_apply (coordSignE R r ℓ x i) (coordCompE R r ℓ x y) a).symm.trans
    (congrArg (fun f => f.hom a) (coordSignE_comp_coordCompE R r ℓ x i y))

/-- The sign change `s_i` of `π_* Λ` acts on the stalk coordinates by `F ↦ F ∘ s_i`. -/
theorem coordPsiE_sign (i : Fin r) (a : coordStalkE R r ℓ x) :
    coordPsiE R r ℓ x ((coordSignE R r ℓ x i).hom a) =
      fun y => coordPsiE R r ℓ x a (coordLiftsSign i y) :=
  funext fun y => coordCompE_sign_apply R r ℓ x i y a

end Coordinates

section Additive

variable {C : Type*} [Category C] [Preadditive C] (S : C ⥤ AddCommGrpCat.{u + 1}) [S.Additive]

theorem map_neg_natCast_apply {X : C} (k : ℕ) (a : S.obj X) :
    (S.map (-(k : OldEnd X))).hom a = -(k • a) := by
  have : (k : OldEnd X) = k • 𝟙 X := by rw [← nsmul_one]; rfl
  rw [this, S.map_neg, S.map_nsmul, S.map_id]
  simp

theorem map_one_sub_apply {X : C} (g : OldEnd X) (a : S.obj X) :
    (S.map (1 - g)).hom a = a - (S.map g).hom a := by
  rw [S.map_sub]
  have : (1 : OldEnd X) = 𝟙 X := rfl
  rw [this, S.map_id]
  simp

theorem map_mul_apply {X : C} (g c : OldEnd X) (a : S.obj X) :
    (S.map (g * c)).hom a = (S.map g).hom ((S.map c).hom a) := by
  rw [OldEnd.mul_def, S.map_comp]
  exact comp_hom_apply _ _ _

end Additive

section CoordIdem

variable (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r)))

/-- The factor `(1 - s_i) * (-(ℓ-1)/2)` of `coordIdem`. -/
abbrev coordFactor (i : Fin r) : OldEnd (coordPushConst R r ℓ) :=
  (1 - coordSign R r ℓ i) * (-(((ℓ - 1) / 2 : ℕ) : OldEnd (coordPushConst R r ℓ)))

/-- The coefficient `h = -(ℓ - 1)/2 = 1/2` in `ZMod ℓ`. -/
def coordHalf (ℓ : ℕ) [Fact ℓ.Prime] : ZMod ℓ := -(((ℓ - 1) / 2 : ℕ) : ZMod ℓ)

theorem two_mul_coordHalf (hℓ2 : ℓ ≠ 2) : 2 * coordHalf ℓ = 1 := by
  obtain ⟨k, hk⟩ := (Fact.out : ℓ.Prime).eq_two_or_odd'.resolve_left hℓ2
  have h1 : ((ℓ - 1) / 2 : ℕ) = k := by omega
  have h0 : ((ℓ : ℕ) : ZMod ℓ) = 0 := ZMod.natCast_self ℓ
  unfold coordHalf
  rw [h1]
  have h3 : ((ℓ : ℕ) : ZMod ℓ) = 2 * k + 1 := by
    have := congrArg (Nat.cast : ℕ → ZMod ℓ) hk
    push_cast at this
    exact this
  rw [h0] at h3
  linear_combination h3

/-- The stalk of the factor `(1 - s_i) * (-(ℓ-1)/2)` of `coordIdem`. -/
def coordFactorE (i : Fin r) : coordStalkE R r ℓ x ⟶ coordStalkE R r ℓ x :=
  (smallEtaleStalkAb (x ≫ coordTorusJ R r)).map (coordFactor R r ℓ i)

theorem coordFactorE_apply (i : Fin r) (a : coordStalkE R r ℓ x) :
    (coordFactorE R r ℓ x i).hom a =
      (-(((ℓ - 1) / 2 : ℕ) • a)) - (coordSignE R r ℓ x i).hom (-(((ℓ - 1) / 2 : ℕ) • a)) := by
  have e1 := map_mul_apply (smallEtaleStalkAb (x ≫ coordTorusJ R r)) (1 - coordSign R r ℓ i)
    (-(((ℓ - 1) / 2 : ℕ) : OldEnd (coordPushConst R r ℓ))) a
  have e2 := map_one_sub_apply (smallEtaleStalkAb (x ≫ coordTorusJ R r)) (coordSign R r ℓ i)
    (((smallEtaleStalkAb (x ≫ coordTorusJ R r)).map
      (-(((ℓ - 1) / 2 : ℕ) : OldEnd (coordPushConst R r ℓ)))).hom a)
  have e3 := map_neg_natCast_apply (smallEtaleStalkAb (x ≫ coordTorusJ R r))
    ((ℓ - 1) / 2) (X := coordPushConst R r ℓ) a
  rw [e3] at e1 e2
  exact e1.trans e2

theorem coordSignTorsorData_s [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : CoordLifts x) (i : Fin r) :
    (coordSignTorsorData h2 y0).s i = coordLiftsSign i := rfl

/-- **Stalk of a single factor**: `(1 - s_i) * (-(ℓ-1)/2)` acts on the coordinates as
`h • (F - F ∘ s_i)`. -/
theorem coordPsiE_factor [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : CoordLifts x) (i : Fin r)
    (a : coordStalkE R r ℓ x) :
    coordPsiE R r ℓ x ((coordFactorE R r ℓ x i).hom a) =
      (coordSignTorsorData h2 y0).factor (Λ := ZMod ℓ) (M := ULift (ZMod ℓ)) (coordHalf ℓ) i
        (coordPsiE R r ℓ x a) := by
  rw [coordFactorE_apply]
  exact SignTorsorData.equiv_factor_eq (coordSignTorsorData h2 y0) (coordPsiE R r ℓ x)
    (coordSignE R r ℓ x i).hom i (coordLiftsSign i) (coordSignTorsorData_s R r x h2 y0 i)
    (coordPsiE_sign R r ℓ x i) ((ℓ - 1) / 2) (coordHalf ℓ) rfl a

/-- The stalk of a product of factors. -/
def coordProdE (L : List (Fin r)) : coordStalkE R r ℓ x ⟶ coordStalkE R r ℓ x :=
  (smallEtaleStalkAb (x ≫ coordTorusJ R r)).map ((L.map (coordFactor R r ℓ)).prod)

theorem coordProdE_cons (i : Fin r) (L : List (Fin r)) (a : coordStalkE R r ℓ x) :
    (coordProdE R r ℓ x (i :: L)).hom a =
      (coordFactorE R r ℓ x i).hom ((coordProdE R r ℓ x L).hom a) := by
  have := map_mul_apply (smallEtaleStalkAb (x ≫ coordTorusJ R r)) (coordFactor R r ℓ i)
    ((L.map (coordFactor R r ℓ)).prod) a
  unfold coordProdE coordFactorE
  rw [List.map_cons, List.prod_cons]
  exact this

theorem coordPsiE_prod [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : CoordLifts x) (L : List (Fin r))
    (a : coordStalkE R r ℓ x) :
    coordPsiE R r ℓ x ((coordProdE R r ℓ x L).hom a) =
      (coordSignTorsorData h2 y0).eL (Λ := ZMod ℓ) (M := ULift (ZMod ℓ)) (coordHalf ℓ) L
        (coordPsiE R r ℓ x a) := by
  induction L generalizing a with
  | nil =>
    have h1 : (coordProdE R r ℓ x []).hom a = a := by
      unfold coordProdE
      simp only [List.map_nil, List.prod_nil, OldEnd.one_def]
      rw [(smallEtaleStalkAb (x ≫ coordTorusJ R r)).map_id (coordPushConst R r ℓ)]
      rfl
    rw [h1]
    simp [SignTorsorData.eL]
  | cons i L ih =>
    rw [coordProdE_cons, coordPsiE_factor R r ℓ x h2 y0, ih]
    simp [SignTorsorData.eL]

theorem coordSignTorsorData_q [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : CoordLifts x) :
    (coordSignTorsorData h2 y0).q = coordLiftsQ := rfl

theorem coordSignTorsorData_σ [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : CoordLifts x) :
    (coordSignTorsorData h2 y0).σ = coordCoverLiftsSigma := rfl

theorem coordPsiE_stalkQ [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : CoordLifts x)
    (b : coordStalkB R r ℓ x) :
    coordPsiE R r ℓ x ((coordStalkQ R r ℓ x).hom b) =
      (coordSignTorsorData h2 y0).Phi (ULift (ZMod ℓ)) (coordPhiB R r ℓ x b) := by
  funext y
  rw [SignTorsorData.Phi_apply, coordSignTorsorData_q, coordSignTorsorData_σ, coordPsiE_apply,
    coordPhiB_apply, coordPhiB_apply]
  have h := congrArg (fun f => f.hom b) (coordStalkQ_comp_coordCompE R r ℓ x y)
  exact (comp_hom_apply (coordStalkQ R r ℓ x) (coordCompE R r ℓ x y) b).symm.trans h

/-- The stalk of `e = coordIdem` on `(π_* Λ)_{x ≫ J}`. -/
def coordIdemE (hℓ2 : ℓ ≠ 2) : coordStalkE R r ℓ x ⟶ coordStalkE R r ℓ x :=
  (smallEtaleStalkAb (x ≫ coordTorusJ R r)).map (coordIdem R r ℓ hℓ2)

theorem coordIdemE_eq_coordProdE (hℓ2 : ℓ ≠ 2) :
    coordIdemE R r ℓ x hℓ2 = coordProdE R r ℓ x (List.finRange r) := rfl

theorem coordIdemE_idem (hℓ2 : ℓ ≠ 2) :
    coordIdemE R r ℓ x hℓ2 ≫ coordIdemE R r ℓ x hℓ2 = coordIdemE R r ℓ x hℓ2 := by
  unfold coordIdemE
  rw [← Functor.map_comp]
  exact congrArg _ (coordIdem_idem R r ℓ hℓ2)

/-- The stalk at `x` of `coordKummerPre`, composed with the identification of the stalk of
`J⁻¹ (im e)` with the image of the stalk of `e`. -/
def coordStalkP (hℓ2 : ℓ ≠ 2) : coordStalkB R r ℓ x ⟶ Abelian.image (coordIdemE R r ℓ x hℓ2) :=
  (smallEtaleStalkAb x).map (coordKummerPre R r ℓ hℓ2) ≫
    (smallEtaleStalkPullbackAbIso (coordTorusJ R r) x).hom.app (Abelian.image (coordIdem R r ℓ hℓ2)) ≫
    (smallEtaleStalkAbImageIso (x ≫ coordTorusJ R r) (coordIdem R r ℓ hℓ2)).hom

theorem coordStalkP_comp_ι (hℓ2 : ℓ ≠ 2) :
    coordStalkP R r ℓ x hℓ2 ≫ Abelian.image.ι (coordIdemE R r ℓ x hℓ2) =
      coordStalkQ R r ℓ x ≫ coordIdemE R r ℓ x hℓ2 := by
  have nat := (smallEtaleStalkPullbackAbIso (coordTorusJ R r) x).hom.naturality
    (Abelian.factorThruImage (coordIdem R r ℓ hℓ2))
  unfold coordStalkP coordStalkQ coordIdemE
  rw [coordKummerPre_eq, Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  erw [reassoc_of% nat]
  erw [ChowlaDraft.map_factorThruImage_comp_mapImageIso_hom_assoc (smallEtaleStalkAb (x ≫ coordTorusJ R r))]
  rw [Abelian.image.fac]

theorem iso_hom_inv_apply {X Y : AddCommGrpCat.{u + 1}} (i : X ≅ Y) (m : Y) :
    i.hom.hom (i.inv.hom m) = m :=
  (comp_hom_apply i.inv i.hom m).symm.trans (by rw [Iso.inv_hom_id]; rfl)

theorem coordStalkUnit_comp_coordStalkP (hℓ2 : ℓ ≠ 2) :
    coordStalkUnit R r ℓ x ≫ coordStalkP R r ℓ x hℓ2 = 0 := by
  have h := forget_unit_comp_coordKummerPre R r ℓ hℓ2
  unfold coordStalkP
  rw [← Category.assoc]
  have h' : coordStalkUnit R r ℓ x ≫ (smallEtaleStalkAb x).map (coordKummerPre R r ℓ hℓ2) = 0 := by
    unfold coordStalkUnit
    erw [← Functor.map_comp]
    erw [h]
    exact Functor.map_zero _ _ _
  rw [h', zero_comp]

theorem coordPhiB_unit (m : ULift (ZMod ℓ)) :
    coordPhiB R r ℓ x ((coordStalkUnit R r ℓ x).hom ((coordStalkConst R r ℓ x).inv.hom m)) =
      fun _ => m := by
  funext z
  rw [coordPhiB_apply]
  have h := congrArg (fun f => f.hom ((coordStalkConst R r ℓ x).inv.hom m))
    (coordStalkUnit_comp_coordCompB R r ℓ x z)
  exact ((comp_hom_apply (coordStalkUnit R r ℓ x) (coordCompB R r ℓ x z) _).symm.trans h).trans
    (iso_hom_inv_apply (coordStalkConst R r ℓ x) m)

theorem coordPsiE_idem [IsAlgClosed Ω] (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) (y0 : CoordLifts x)
    (a : coordStalkE R r ℓ x) :
    coordPsiE R r ℓ x ((coordIdemE R r ℓ x hℓ2).hom a) =
      (coordSignTorsorData h2 y0).eL (Λ := ZMod ℓ) (M := ULift (ZMod ℓ)) (coordHalf ℓ)
        (List.finRange r) (coordPsiE R r ℓ x a) := by
  rw [coordIdemE_eq_coordProdE]
  exact coordPsiE_prod R r ℓ x h2 y0 _ a

theorem coordPsiE_stalkP [IsAlgClosed Ω] (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) (y0 : CoordLifts x)
    (b : coordStalkB R r ℓ x) :
    coordPsiE R r ℓ x ((Abelian.image.ι (coordIdemE R r ℓ x hℓ2)).hom
      ((coordStalkP R r ℓ x hℓ2).hom b)) =
      (coordSignTorsorData h2 y0).Phi (ULift (ZMod ℓ)) (coordPhiB R r ℓ x b) := by
  have h := congrArg (fun f => f.hom b) (coordStalkP_comp_ι R r ℓ x hℓ2)
  have h' := (comp_hom_apply (coordStalkP R r ℓ x hℓ2) (Abelian.image.ι (coordIdemE R r ℓ x hℓ2)) b).symm.trans
    (h.trans (comp_hom_apply (coordStalkQ R r ℓ x) (coordIdemE R r ℓ x hℓ2) b))
  rw [h', coordPsiE_idem R r ℓ x hℓ2 h2 y0, coordPsiE_stalkQ R r ℓ x h2 y0]
  exact (coordSignTorsorData h2 y0).eL_apply_of_mem (two_mul_coordHalf ℓ hℓ2) _
    ((coordSignTorsorData h2 y0).Phi_mem_antiInv _)

/-- **The stalk of the cokernel map is an isomorphism**, in fibre coordinates (sign-torsor
algebra). -/
theorem isIso_coordStalk_desc (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) (y0 : CoordLifts x) :
    IsIso (cokernel.desc (coordStalkUnit R r ℓ x) (coordStalkP R r ℓ x hℓ2)
      (coordStalkUnit_comp_coordStalkP R r ℓ x hℓ2)) := by
  classical
  have hP := coordPsiE_stalkP R r ℓ x hℓ2 h2 y0
  have he := coordPsiE_idem R r ℓ x hℓ2 h2 y0
  have hh := two_mul_coordHalf ℓ hℓ2
  generalize coordSignTorsorData h2 y0 = D at hP he
  generalize coordHalf ℓ = h at hP he hh
  exact isIso_cokernel_desc_of_signTorsor D (Λ := ZMod ℓ)
    (M := ULift (ZMod ℓ)) (h := h) hh (List.finRange r)
    (fun i => List.mem_finRange i)
    (coordStalkUnit R r ℓ x) (coordIdemE R r ℓ x hℓ2) (coordIdemE_idem R r ℓ x hℓ2)
    (coordStalkP R r ℓ x hℓ2) (coordStalkUnit_comp_coordStalkP R r ℓ x hℓ2)
    (coordPhiB R r ℓ x) (coordPhiB R r ℓ x).bijective (coordPsiE R r ℓ x)
    (coordPsiE R r ℓ x).bijective (map_zero _)
    (fun m => ⟨_, coordPhiB_unit R r ℓ x m⟩) hP he

/-- The map `S.map coordKummerPre` composed with the (isomorphic) identification gives
`coordStalkP`, so the two `cokernel.desc`s differ by an isomorphism. -/
theorem desc_coordStalkP_eq (hℓ2 : ℓ ≠ 2) :
    cokernel.desc (coordStalkUnit R r ℓ x) (coordStalkP R r ℓ x hℓ2)
      (coordStalkUnit_comp_coordStalkP R r ℓ x hℓ2) =
    cokernel.desc (coordStalkUnit R r ℓ x) ((smallEtaleStalkAb x).map (coordKummerPre R r ℓ hℓ2))
      (by
        have h := forget_unit_comp_coordKummerPre R r ℓ hℓ2
        unfold coordStalkUnit
        erw [← Functor.map_comp]
        erw [h]
        exact Functor.map_zero _ _ _) ≫
    ((smallEtaleStalkPullbackAbIso (coordTorusJ R r) x).hom.app
        (Abelian.image (coordIdem R r ℓ hℓ2)) ≫
      (smallEtaleStalkAbImageIso (x ≫ coordTorusJ R r) (coordIdem R r ℓ hℓ2)).hom) := by
  refine coequalizer.hom_ext ?_
  simp [coordStalkP]
  erw [cokernel.π_desc_assoc]
  rfl

end CoordIdem

section Main

variable (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Stalk computation** (needs `2` invertible: for `r = 0` over `𝔽₂` both sides differ):
`coordKummerMap` is an isomorphism on every geometric stalk.  In fibre coordinates,
`(π_*Λ)_x = Λ^Y` for the `(ℤ/2)^r`-torsor `Y` of lifts of `x` along squaring (Stacks 03QP),
`(ρ_*Λ)_x = Λ^Z`, `e` is the projector onto the anti-invariants, and
`Λ^Z/Λ ≅ (im e)_x` (`SignTorsorData`). -/
theorem isIso_stalk_coordKummerMap (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R))
    (x : GeometricPoint (Spec (CommRingCat.of (coordTorus R r)))) :
    IsIso ((smallEtaleStalkAb x.hom).map (coordKummerMap R r ℓ hℓ2)) := by
  obtain ⟨y0, hy0⟩ := exists_lift_coordTorusSqHom (R := R) (r := r) x.hom
  have key := isIso_coordStalk_desc R r ℓ x.hom hℓ2 h2 ⟨y0, hy0⟩
  have e := desc_coordStalkP_eq R r ℓ x.hom hℓ2
  rw [e] at key
  haveI h1 : IsIso ((smallEtaleStalkPullbackAbIso (coordTorusJ R r) x.hom).hom.app
        (Abelian.image (coordIdem R r ℓ hℓ2))) :=
    inferInstanceAs (IsIso ((smallEtaleStalkPullbackAbIso (coordTorusJ R r) x.hom).app
        (Abelian.image (coordIdem R r ℓ hℓ2))).hom)
  haveI h2' : IsIso (smallEtaleStalkAbImageIso (x.hom ≫ coordTorusJ R r) (coordIdem R r ℓ hℓ2)).hom :=
    Iso.isIso_hom _
  haveI hg : IsIso ((smallEtaleStalkPullbackAbIso (coordTorusJ R r) x.hom).hom.app
        (Abelian.image (coordIdem R r ℓ hℓ2)) ≫
      (smallEtaleStalkAbImageIso (x.hom ≫ coordTorusJ R r) (coordIdem R r ℓ hℓ2)).hom) := inferInstance
  have hmap := ((@isIso_comp_right_iff _ _ _ _ _ _ _ hg).1 key)
  haveI : (etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r)))).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  unfold coordKummerMap
  exact (isIso_smallEtaleStalkAb_map_iso_comp_cokernel_desc_iff x.hom _ (coordKummerPre R r ℓ hℓ2)
    (forget_unit_comp_coordKummerPre R r ℓ hℓ2)
    (PreservesCokernel.iso (etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r))))
      (coordKummerUnit R r ℓ))).2 hmap

end Main

theorem exists_stalkwise_iso_kummer_to_pullback_image (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) :
    ∃ ψ : (etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r)))).obj
          (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ
            (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r))) ⟶
        (smallEtalePullbackAb
          (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))))).obj
          (Abelian.image (coordIdem R r ℓ hℓ2)),
      ∀ x : GeometricPoint (Spec (CommRingCat.of (coordTorus R r))),
        IsIso ((smallEtaleStalkAb x.hom).map ψ) :=
  ⟨coordKummerMap R r ℓ hℓ2, isIso_stalk_coordKummerMap R r ℓ hℓ2 h2⟩

/-- **Torus identification**: `j⁻¹ (im e)` is the Kummer sheaf of `x₁⋯x_r`, from
`exists_stalkwise_iso_kummer_to_pullback_image` and the stalkwise isomorphism criterion. -/
theorem nonempty_pullback_image_coordIdem_iso (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) :
    Nonempty ((smallEtalePullbackAb
        (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))))).obj
          (Abelian.image (coordIdem R r ℓ hℓ2)) ≅
        (etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r)))).obj
          (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ
            (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r)))) := by
  obtain ⟨ψ, hψ⟩ := exists_stalkwise_iso_kummer_to_pullback_image R r ℓ hℓ2 h2
  haveI : IsIso ψ := (isIso_iff_forall_isIso_smallEtaleStalkAb ψ).2 hψ
  exact ⟨(asIso ψ).symm⟩

end ChowlaDraft.Pencil
