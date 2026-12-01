module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordSquareOnKummer
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.BaseChangeConstStalkOn
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorusLiftsOn
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordKummerLiftsOn
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorusSignOn
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.SignTorsorAlgebra
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.SignTorsorCokernel
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.FibreCompBijective
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ConstPullbackStalk
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorusStalk
public import LeanEval.Chowla.ChowlaDraft.Etale.StalkCokernelImage

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Stalkwise bijectivity of `coordKummerMapOn` (alternative proof)

The `I`-version of `CoordTorusStalk.lean`, as a hedge for `CoordSquareOnStalk.lean`:
in fibre coordinates `(ρ_*Λ)_x = Λ^Z`, `(π_{I*}Λ)_{x ≫ j} = Λ^Y` for the lifts `Y` of `x` along
the squaring map of the `I`-torus, `coordSignOn i` (`i ∈ I`) permutes the components, and
`coordKummerPreOn` becomes `Φ f (y) = f(y ≫ q) - f(y ≫ q ≫ σ)`.  The sign-torsor algebra
(`SignTorsorCokernel.lean`), with the index type `{i // i ∈ I.toList}`, concludes.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

universe u

namespace ChowlaDraft.Pencil.CoordSquareOnStalkAlt

open SignTorsor

section Torsor

variable {R : Type u} [CommRing R] {r : ℕ} {I : Finset (Fin r)} {Ω : Type u} [Field Ω]

/-- The lifts of `x` along the squaring map of the `I`-torus. -/
abbrev Lifts (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))) :=
  {y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))) // y ≫ coordTorusSqHomOn R r I = x}

/-- The lifts of `x` along the cover `ρ`. -/
abbrev CoverLifts (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))) :=
  {z : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (ChowlaDraft.QuadraticCover.Ring (coordKummerGOn R r I))) // z ≫ coordKummerCoverOn R r I = x}

variable {x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))}

/-- The sign change `σ_i` (`i ∈ I`) acting on lifts. -/
def liftsSign {i : Fin r} (hi : i ∈ I) : Equiv.Perm (Lifts x) where
  toFun y := ⟨y.1 ≫ coordTorusSignOn R r I i, by
    rw [Category.assoc, coordTorusSignOn_comp_sqHom R r I hi, y.2]⟩
  invFun y := ⟨y.1 ≫ coordTorusSignOn R r I i, by
    rw [Category.assoc, coordTorusSignOn_comp_sqHom R r I hi, y.2]⟩
  left_inv y := Subtype.ext (by simp [coordTorusSignOn_comp_self])
  right_inv y := Subtype.ext (by simp [coordTorusSignOn_comp_self])

/-- The deck involution `σ` acting on lifts along `ρ`. -/
def coverSigma : Equiv.Perm (CoverLifts x) where
  toFun z := ⟨z.1 ≫ coordKummerSigmaOn R r I, by
    rw [Category.assoc, coordKummerSigmaOn_comp_cover, z.2]⟩
  invFun z := ⟨z.1 ≫ coordKummerSigmaOn R r I, by
    rw [Category.assoc, coordKummerSigmaOn_comp_cover, z.2]⟩
  left_inv z := Subtype.ext (by simp [coordKummerSigmaOn_comp_self])
  right_inv z := Subtype.ext (by simp [coordKummerSigmaOn_comp_self])

/-- `y ↦ y ≫ q`. -/
def liftsQ (y : Lifts x) : CoverLifts x :=
  ⟨y.1 ≫ coordKummerQOn R r I, coordKummerQOn_lift y.2⟩

/-- **The sign torsor of lifts** (`I`-version of `coordSignTorsorData`). -/
def signData [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : Lifts x) :
    SignTorsorData (Lifts x) (CoverLifts x) {i // i ∈ I.toList} where
  s i := liftsSign (Finset.mem_toList.1 i.2)
  σ := coverSigma
  q := liftsQ
  y0 := y0
  z0 := liftsQ y0
  s_s i y := Subtype.ext (by
    show (y.1 ≫ coordTorusSignOn R r I i.1) ≫ coordTorusSignOn R r I i.1 = y.1
    simp [coordTorusSignOn_comp_self])
  s_comm i j y := Subtype.ext (by
    show (y.1 ≫ coordTorusSignOn R r I j.1) ≫ coordTorusSignOn R r I i.1 =
      (y.1 ≫ coordTorusSignOn R r I i.1) ≫ coordTorusSignOn R r I j.1
    simp only [Category.assoc, coordTorusSignOn_comm R r I i.1 j.1])
  gen S h0 hS y := by
    classical
    let S' : Set (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))) :=
      {y | ∃ hy : y ≫ coordTorusSqHomOn R r I = x, (⟨y, hy⟩ : Lifts x) ∈ S}
    have key := coordTorusSqHomOn_lifts_gen h2 x y0.1 y0.2 S' ⟨y0.2, h0⟩ (by
      rintro i hi y ⟨hy, hyS⟩
      have hy' : (y ≫ coordTorusSignOn R r I i) ≫ coordTorusSqHomOn R r I = x := by
        rw [Category.assoc, coordTorusSignOn_comp_sqHom R r I hi]; exact hy
      exact ⟨hy', hS ⟨i, Finset.mem_toList.2 hi⟩ _ hyS⟩) y.1 y.2
    obtain ⟨hy, hyS⟩ := key
    exact hyS
  σ_σ z := Subtype.ext (by
    show (z.1 ≫ coordKummerSigmaOn R r I) ≫ coordKummerSigmaOn R r I = z.1
    simp [coordKummerSigmaOn_comp_self])
  z_ne := by
    intro h
    refine coordKummerOn_lifts_ne h2 y0.1 ?_
    have := congrArg Subtype.val h
    change y0.1 ≫ coordKummerQOn R r I = (y0.1 ≫ coordKummerQOn R r I) ≫
      coordKummerSigmaOn R r I at this
    rwa [Category.assoc] at this
  z_cases z :=
    ((coordKummerOn_lifts_iff h2 y0.2 z.1).1 z.2).imp
      (fun h => Subtype.ext h) (fun h => Subtype.ext (h.trans (Category.assoc _ _ _).symm))
  q_s i y := Subtype.ext (by
    show (y.1 ≫ coordTorusSignOn R r I i.1) ≫ coordKummerQOn R r I =
      (y.1 ≫ coordKummerQOn R r I) ≫ coordKummerSigmaOn R r I
    rw [Category.assoc, coordTorusSignOn_comp_coordKummerQOn R r I (Finset.mem_toList.1 i.2),
      Category.assoc])

end Torsor

section Coordinates

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ) [Fact ℓ.Prime]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))

/-- The underlying abelian sheaf of `ρ⁻¹ Λ`. -/
abbrev kummerK : Sheaf (Spec (CommRingCat.of
    (ChowlaDraft.QuadraticCover.Ring (coordKummerGOn R r I)))).smallEtaleTopology Ab.{u + 1} :=
  (etaleModuleForgetAb (ZMod ℓ) _).obj ((etaleModuleInverseImage (ZMod ℓ)
    (coordKummerCoverOn R r I)).obj (coordKummerConstOn R r I ℓ))

/-- The stalk at `x` of `ρ_* ρ⁻¹ Λ`. -/
abbrev stalkB : AddCommGrpCat.{u + 1} :=
  (smallEtaleStalkAb x).obj ((smallEtalePushforwardAb (coordKummerCoverOn R r I)).obj
    (kummerK R r I ℓ))

/-- The `z`-component of `(ρ_* ρ⁻¹ Λ)_x`, `z` a lift of `x` along `ρ`. -/
def compB (z : CoverLifts x) : stalkB R r I ℓ x ⟶ zmodAb ℓ :=
  fibreComp (coordKummerCoverOn R r I) z.1 z.2 (kummerK R r I ℓ) ≫
    (smallEtaleStalkAb z.1).map (forgetInvImageIso ℓ (coordKummerCoverOn R r I)).hom ≫
    (constStalkIso z.1 (zmodAb ℓ)).hom

theorem compB_apply (z : CoverLifts x) (b : stalkB R r I ℓ x) :
    (compB R r I ℓ x z).hom b = (constStalkIso z.1 (zmodAb ℓ)).hom.hom
      (((smallEtaleStalkAb z.1).map (forgetInvImageIso ℓ (coordKummerCoverOn R r I)).hom).hom
      ((fibreComp (coordKummerCoverOn R r I) z.1 z.2 (kummerK R r I ℓ)).hom b)) := rfl

theorem compB_bijective :
    Function.Bijective (fun (b : stalkB R r I ℓ x) (z : CoverLifts x) =>
      (compB R r I ℓ x z).hom b) :=
  bijective_comp_reindex (G := fun t : CoverLifts x =>
        ((smallEtaleStalkAb t.1).obj (kummerK R r I ℓ) : Type (u + 1))) id Function.bijective_id
    (fun z => (constStalkIso z.1 (zmodAb ℓ)).hom.hom ∘
      ((smallEtaleStalkAb z.1).map (forgetInvImageIso ℓ (coordKummerCoverOn R r I)).hom).hom)
    (fun z => (ConcreteCategory.bijective_of_isIso (constStalkIso z.1 (zmodAb ℓ)).hom).comp
      (ConcreteCategory.bijective_of_isIso
        ((smallEtaleStalkAb z.1).map (forgetInvImageIso ℓ (coordKummerCoverOn R r I)).hom)))
    (fun (a : stalkB R r I ℓ x) (t : CoverLifts x) =>
      (fibreComp (coordKummerCoverOn R r I) t.1 t.2 (kummerK R r I ℓ)).hom a)
    (bijective_fibreComp (coordKummerCoverOn R r I) (kummerK R r I ℓ) (x := x)) _
    (fun b z => compB_apply R r I ℓ x z b)

/-- `(ρ_* ρ⁻¹ Λ)_x ≃ Λ^Z`. -/
def phiB : stalkB R r I ℓ x ≃+ (CoverLifts x → ULift (ZMod ℓ)) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun b z => (compB R r I ℓ x z).hom b)
    (fun a b => by funext z; exact map_add _ _ _)) (compB_bijective R r I ℓ x)

lemma liftsJ_comp (y : Lifts x) :
    (y.1 ≫ coordTorusJOn R r I) ≫ coordSquareOn R r I = x ≫ coordTorusJOn R r I := by
  rw [Category.assoc, ← coordKummerOn_square, ← Category.assoc, y.2]

/-- The lifts of `x ≫ j` along `π_I` (the squaring map of `𝔸^r`). -/
abbrev ALifts :=
  {w : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin r) R)) //
    w ≫ coordSquareOn R r I = x ≫ coordTorusJOn R r I}

/-- `y ↦ y ≫ j`. -/
def liftsJ (y : Lifts x) : ALifts R r I x := ⟨y.1 ≫ coordTorusJOn R r I, liftsJ_comp R r I x y⟩

/-- The inverse of `liftsJ`, from the pullback property of the squaring square. -/
def liftsBack (t : ALifts R r I x) : Lifts x :=
  ⟨(coordKummerOn_isPullback R r I).lift x t.1 t.2.symm,
    (coordKummerOn_isPullback R r I).lift_fst _ _ _⟩

theorem liftsJ_liftsBack (t : ALifts R r I x) : liftsJ R r I x (liftsBack R r I x t) = t :=
  Subtype.ext ((coordKummerOn_isPullback R r I).lift_snd _ _ _)

theorem liftsBack_liftsJ (y : Lifts x) : liftsBack R r I x (liftsJ R r I x y) = y :=
  Subtype.ext ((coordKummerOn_isPullback R r I).hom_ext
    (((coordKummerOn_isPullback R r I).lift_fst _ _ _).trans y.2.symm)
    ((coordKummerOn_isPullback R r I).lift_snd _ _ _))

theorem liftsJ_bijective : Function.Bijective (liftsJ R r I x) :=
  ⟨fun y y' h => by
    have := congrArg (liftsBack R r I x) h
    rwa [liftsBack_liftsJ, liftsBack_liftsJ] at this,
   fun t => ⟨liftsBack R r I x t, liftsJ_liftsBack R r I x t⟩⟩

/-- The stalk at `x ≫ j` of `π_{I*} Λ`. -/
abbrev stalkE : AddCommGrpCat.{u + 1} :=
  (smallEtaleStalkAb (x ≫ coordTorusJOn R r I)).obj (coordPushConstOn R r I ℓ)

/-- The `y`-component of `(π_{I*} Λ)_{x ≫ j}`, `y` a lift of `x` along squaring of the torus. -/
def compE (y : Lifts x) : stalkE R r I ℓ x ⟶ zmodAb ℓ :=
  fibreComp (coordSquareOn R r I) (liftsJ R r I x y).1 (liftsJ R r I x y).2
    (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)) ≫
    (constStalkIso (liftsJ R r I x y).1 (zmodAb ℓ)).hom

theorem compE_eq (y : Lifts x) : compE R r I ℓ x y =
    fibreComp (coordSquareOn R r I) (liftsJ R r I x y).1 (liftsJ R r I x y).2
    (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)) ≫
    (constStalkIso (liftsJ R r I x y).1 (zmodAb ℓ)).hom := rfl

theorem compE_eq' (y : Lifts x) : compE R r I ℓ x y =
    fibreComp (coordSquareOn R r I) (y.1 ≫ coordTorusJOn R r I) (liftsJ_comp R r I x y)
    (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)) ≫
    (constStalkIso (y.1 ≫ coordTorusJOn R r I) (zmodAb ℓ)).hom := rfl

theorem compE_apply2 (y : Lifts x) (b : stalkE R r I ℓ x) :
    (fibreComp (coordSquareOn R r I) (liftsJ R r I x y).1 (liftsJ R r I x y).2
    (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)) ≫
    (constStalkIso (liftsJ R r I x y).1 (zmodAb ℓ)).hom).hom b =
      (constStalkIso (liftsJ R r I x y).1 (zmodAb ℓ)).hom.hom
      ((fibreComp (coordSquareOn R r I) (liftsJ R r I x y).1 (liftsJ R r I x y).2
        (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))).hom b) := rfl

theorem compE_apply (y : Lifts x) (b : stalkE R r I ℓ x) :
    (compE R r I ℓ x y).hom b = (constStalkIso (liftsJ R r I x y).1 (zmodAb ℓ)).hom.hom
      ((fibreComp (coordSquareOn R r I) (liftsJ R r I x y).1 (liftsJ R r I x y).2
        (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))).hom b) := by
  rw [compE_eq]; exact compE_apply2 R r I ℓ x y b

theorem compE_bijective :
    Function.Bijective (fun (b : stalkE R r I ℓ x) (y : Lifts x) => (compE R r I ℓ x y).hom b) := by
  haveI : IsFinite (coordSquareOn R r I) := isFinite_coordSquareOn R r I
  exact bijective_comp_reindex (G := fun t : ALifts R r I x =>
      ((smallEtaleStalkAb t.1).obj (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
        (zmodAb ℓ)) : Type (u + 1)))
    (liftsJ R r I x) (liftsJ_bijective R r I x)
    (fun y => (constStalkIso (liftsJ R r I x y).1 (zmodAb ℓ)).hom.hom)
    (fun y => ConcreteCategory.bijective_of_isIso (constStalkIso (liftsJ R r I x y).1
      (zmodAb ℓ)).hom)
    (fun (a : stalkE R r I ℓ x) (t : ALifts R r I x) => (fibreComp (coordSquareOn R r I) t.1 t.2
      (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))).hom a)
    (bijective_fibreComp (coordSquareOn R r I) (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
          (zmodAb ℓ)) (x := x ≫ coordTorusJOn R r I)) _
    (fun b y => compE_apply R r I ℓ x y b)

/-- `(π_{I*} Λ)_{x ≫ j} ≃ Λ^Y`. -/
def psiE : stalkE R r I ℓ x ≃+ (Lifts x → ULift (ZMod ℓ)) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun b y => (compE R r I ℓ x y).hom b)
    (fun a b => by funext z; exact map_add _ _ _)) (compE_bijective R r I ℓ x)

theorem psiE_apply (a : stalkE R r I ℓ x) (y : Lifts x) :
    psiE R r I ℓ x a y = (compE R r I ℓ x y).hom a := rfl

theorem phiB_apply (b : stalkB R r I ℓ x) (z : CoverLifts x) :
    phiB R r I ℓ x b z = (compB R r I ℓ x z).hom b := rfl

end Coordinates

section Core

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ) [Fact ℓ.Prime]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))

/-- The lift `y ≫ q ≫ σ` of `x` along squaring. -/
lemma liftsQσ_lift (y : Lifts x) :
    (y.1 ≫ coordKummerQOn R r I ≫ coordKummerSigmaOn R r I) ≫ coordKummerCoverOn R r I = x := by
  rw [Category.assoc, ← coordTorusSqHomOn_eq_comp_sigma R r I]; exact y.2

/-- The stalk at `x` of the unit `Λ ⟶ ρ_* ρ⁻¹ Λ` (forgotten). -/
abbrev stalkUnit :
    (smallEtaleStalkAb x).obj ((etaleModuleForgetAb (ZMod ℓ)
      (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).obj
      (coordKummerConstOn R r I ℓ)) ⟶ stalkB R r I ℓ x :=
  (smallEtaleStalkAb x).map ((etaleModuleForgetAb (ZMod ℓ)
    (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).map
    (coordKummerUnitOn R r I ℓ))

/-- The identification of the stalk of the constant sheaf `Λ` at `x` with `Λ`. -/
def stalkConst : (smallEtaleStalkAb x).obj ((etaleModuleForgetAb (ZMod ℓ)
      (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).obj
      (coordKummerConstOn R r I ℓ)) ≅ zmodAb ℓ :=
  (smallEtaleStalkAb x).mapIso (forgetConstIso ℓ _) ≪≫ constStalkIso x (zmodAb ℓ)

theorem stalkUnit_comp_compB (z : CoverLifts x) :
    stalkUnit R r I ℓ x ≫ compB R r I ℓ x z = (stalkConst R r I ℓ x).hom := by
  obtain ⟨z, hz⟩ := z
  subst hz
  have h := stalk_forget_unit_comp_fibreComp_forgetInvImageIso ℓ (coordKummerCoverOn R r I) z
  unfold compB stalkUnit stalkConst
  erw [← Category.assoc, ← Category.assoc, h, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

/-- The sheaf-level core of `coordKummerPreOn`, before projecting onto the image of `e`. -/
def preCore : (smallEtalePushforwardAb (coordKummerCoverOn R r I)).obj (kummerK R r I ℓ) ⟶
    (smallEtalePullbackAb (coordTorusJOn R r I)).obj ((smallEtalePushforwardAb
      (coordSquareOn R r I)).obj
      (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))) :=
  (smallEtalePushforwardAb (coordKummerCoverOn R r I)).map
      (forgetInvImageIso ℓ (coordKummerCoverOn R r I)).hom ≫
    pushConstSub (coordKummerQOn R r I) (coordKummerQOn R r I ≫ coordKummerSigmaOn R r I)
        (coordKummerCoverOn R r I) (coordTorusSqHomOn R r I) (coordKummerQOn_comp_cover R r I)
        (coordTorusSqHomOn_eq_comp_sigma R r I) (zmodAb ℓ) ≫
    coordBaseChangeInvOn R r I ℓ

theorem coordKummerPreOn_eq (hℓ2 : ℓ ≠ 2) :
    coordKummerPreOn R r I ℓ hℓ2 = preCore R r I ℓ ≫
      (smallEtalePullbackAb (coordTorusJOn R r I)).map
        (Abelian.factorThruImage (coordIdemOn R r I ℓ hℓ2)) := by
  unfold coordKummerPreOn preCore
  simp only [Category.assoc]
  rfl

/-- The stalk at `x` of `preCore`, followed by the stalk-of-pullback identification. -/
def stalkQ : stalkB R r I ℓ x ⟶ stalkE R r I ℓ x :=
  (smallEtaleStalkAb x).map (preCore R r I ℓ) ≫
    (smallEtaleStalkPullbackAbIso (coordTorusJOn R r I) x).hom.app
    ((smallEtalePushforwardAb (coordSquareOn R r I)).obj
      (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ)))

theorem stalkQ_comp_compE (y : Lifts x) :
    stalkQ R r I ℓ x ≫ compE R r I ℓ x y =
      compB R r I ℓ x (liftsQ y) -
        compB R r I ℓ x (coverSigma (liftsQ y)) := by
  have A := stalk_coordBaseChangeInvOn_comp_fibreComp R r I ℓ y.1 y.2 (liftsJ_comp R r I x y)
  have B := stalk_pushConstSub_comp_fibreComp (coordKummerQOn R r I)
    (coordKummerQOn R r I ≫ coordKummerSigmaOn R r I)
    (coordKummerCoverOn R r I) (coordTorusSqHomOn R r I) (coordKummerQOn_comp_cover R r I)
    (coordTorusSqHomOn_eq_comp_sigma R r I) (zmodAb ℓ) y.1 y.2 (coordKummerQOn_lift y.2)
    (liftsQσ_lift R r I x y)
  have C1 := fibreComp_naturality (coordKummerCoverOn R r I) (x := x) (y.1 ≫ coordKummerQOn R r I)
    (coordKummerQOn_lift y.2) (forgetInvImageIso ℓ (coordKummerCoverOn R r I)).hom
  have C2 := fibreComp_naturality (coordKummerCoverOn R r I) (x := x)
    (y.1 ≫ coordKummerQOn R r I ≫ coordKummerSigmaOn R r I)
    (liftsQσ_lift R r I x y) (forgetInvImageIso ℓ (coordKummerCoverOn R r I)).hom
  unfold stalkQ compB
  rw [compE_eq']
  simp only [preCore, Functor.map_comp, Category.assoc]
  erw [reassoc_of% A]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% B]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  erw [reassoc_of% C1, reassoc_of% C2]
  rfl

end Core

section Idem

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ) [Fact ℓ.Prime]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))

/-- The stalk of `s_i` on `(π_{I*} Λ)_{x ≫ j}`. -/
def signE (i : Fin r) : stalkE R r I ℓ x ⟶ stalkE R r I ℓ x :=
  (smallEtaleStalkAb (x ≫ coordTorusJOn R r I)).map (coordSignOn R r I ℓ i)

theorem liftsSign_comp_J (i : Fin r) (y : Lifts x) :
    (y.1 ≫ coordTorusJOn R r I) ≫ signChange R r i =
      (y.1 ≫ coordTorusSignOn R r I i) ≫ coordTorusJOn R r I := by
  rw [Category.assoc, Category.assoc, coordTorusSignOn_comp_JOn]

theorem signE_comp_compE {i : Fin r} (hi : i ∈ I) (y : Lifts x) :
    signE R r I ℓ x i ≫ compE R r I ℓ x y = compE R r I ℓ x (liftsSign hi y) := by
  have A := stalk_deckAct_comp_fibreComp' (coordSquareOn R r I) (signChange R r i)
    (signChange_comp_coordSquareOn R r I hi) (zmodAb ℓ) (x := x ≫ coordTorusJOn R r I)
    (y.1 ≫ coordTorusJOn R r I) ((y.1 ≫ coordTorusSignOn R r I i) ≫ coordTorusJOn R r I)
    (liftsJ_comp R r I x y) (liftsSign_comp_J R r I x i y)
    (liftsJ_comp R r I x (liftsSign hi y))
  rw [compE_eq', compE_eq']
  unfold signE coordSignOn signActOn
  rw [dif_pos hi]
  erw [reassoc_of% A]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rfl

theorem compE_sign_apply {i : Fin r} (hi : i ∈ I) (y : Lifts x) (a : stalkE R r I ℓ x) :
    (compE R r I ℓ x y).hom ((signE R r I ℓ x i).hom a) =
      (compE R r I ℓ x (liftsSign hi y)).hom a :=
  (comp_hom_apply (signE R r I ℓ x i) (compE R r I ℓ x y) a).symm.trans
    (congrArg (fun f => f.hom a) (signE_comp_compE R r I ℓ x hi y))

/-- The sign change `s_i` of `π_{I*} Λ` acts on the stalk coordinates by `F ↦ F ∘ s_i`. -/
theorem psiE_sign {i : Fin r} (hi : i ∈ I) (a : stalkE R r I ℓ x) :
    psiE R r I ℓ x ((signE R r I ℓ x i).hom a) = fun y => psiE R r I ℓ x a (liftsSign hi y) :=
  funext fun y => compE_sign_apply R r I ℓ x hi y a

/-- The factor `(1 - s_i) * (-(ℓ-1)/2)` of `coordIdemOn`. -/
abbrev factorOn (i : Fin r) : OldEnd (coordPushConstOn R r I ℓ) :=
  (1 - coordSignOn R r I ℓ i) * (-(((ℓ - 1) / 2 : ℕ) : OldEnd (coordPushConstOn R r I ℓ)))

/-- The stalk of the factor `(1 - s_i) * (-(ℓ-1)/2)` of `coordIdemOn`. -/
def factorE (i : Fin r) : stalkE R r I ℓ x ⟶ stalkE R r I ℓ x :=
  (smallEtaleStalkAb (x ≫ coordTorusJOn R r I)).map (factorOn R r I ℓ i)

theorem factorE_apply (i : Fin r) (a : stalkE R r I ℓ x) :
    (factorE R r I ℓ x i).hom a =
      (-(((ℓ - 1) / 2 : ℕ) • a)) - (signE R r I ℓ x i).hom (-(((ℓ - 1) / 2 : ℕ) • a)) := by
  have e1 := map_mul_apply (smallEtaleStalkAb (x ≫ coordTorusJOn R r I))
    (1 - coordSignOn R r I ℓ i) (-(((ℓ - 1) / 2 : ℕ) : OldEnd (coordPushConstOn R r I ℓ))) a
  have e2 := map_one_sub_apply (smallEtaleStalkAb (x ≫ coordTorusJOn R r I))
    (coordSignOn R r I ℓ i)
    (((smallEtaleStalkAb (x ≫ coordTorusJOn R r I)).map
      (-(((ℓ - 1) / 2 : ℕ) : OldEnd (coordPushConstOn R r I ℓ)))).hom a)
  have e3 := map_neg_natCast_apply (smallEtaleStalkAb (x ≫ coordTorusJOn R r I))
    ((ℓ - 1) / 2) (X := coordPushConstOn R r I ℓ) a
  rw [e3] at e1 e2
  exact e1.trans e2

theorem signData_s [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : Lifts x)
    (i : {i // i ∈ I.toList}) :
    (signData h2 y0).s i = liftsSign (Finset.mem_toList.1 i.2) := rfl

/-- **Stalk of a single factor**: acts on the coordinates as `h • (F - F ∘ s_i)`. -/
theorem psiE_factor [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : Lifts x)
    (i : {i // i ∈ I.toList}) (a : stalkE R r I ℓ x) :
    psiE R r I ℓ x ((factorE R r I ℓ x i.1).hom a) =
      (signData h2 y0).factor (Λ := ZMod ℓ) (M := ULift (ZMod ℓ)) (coordHalf ℓ) i
        (psiE R r I ℓ x a) := by
  rw [factorE_apply]
  exact SignTorsor.SignTorsorData.equiv_factor_eq (signData h2 y0) (psiE R r I ℓ x)
    (signE R r I ℓ x i.1).hom i (liftsSign (Finset.mem_toList.1 i.2)) (signData_s R r I x h2 y0 i)
    (psiE_sign R r I ℓ x (Finset.mem_toList.1 i.2)) ((ℓ - 1) / 2) (coordHalf ℓ) rfl a

/-- The stalk of a product of factors. -/
def prodE (L : List {i // i ∈ I.toList}) : stalkE R r I ℓ x ⟶ stalkE R r I ℓ x :=
  (smallEtaleStalkAb (x ≫ coordTorusJOn R r I)).map ((L.map fun i => factorOn R r I ℓ i.1).prod)

theorem prodE_cons (i : {i // i ∈ I.toList}) (L : List {i // i ∈ I.toList})
    (a : stalkE R r I ℓ x) :
    (prodE R r I ℓ x (i :: L)).hom a =
      (factorE R r I ℓ x i.1).hom ((prodE R r I ℓ x L).hom a) := by
  have := map_mul_apply (smallEtaleStalkAb (x ≫ coordTorusJOn R r I)) (factorOn R r I ℓ i.1)
    ((L.map fun i => factorOn R r I ℓ i.1).prod) a
  unfold prodE factorE
  rw [List.map_cons, List.prod_cons]
  exact this

theorem psiE_prod [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : Lifts x)
    (L : List {i // i ∈ I.toList}) (a : stalkE R r I ℓ x) :
    psiE R r I ℓ x ((prodE R r I ℓ x L).hom a) =
      (signData h2 y0).eL (Λ := ZMod ℓ) (M := ULift (ZMod ℓ)) (coordHalf ℓ) L
        (psiE R r I ℓ x a) := by
  induction L generalizing a with
  | nil =>
    have h1 : (prodE R r I ℓ x []).hom a = a := by
      unfold prodE
      simp only [List.map_nil, List.prod_nil, OldEnd.one_def]
      rw [(smallEtaleStalkAb (x ≫ coordTorusJOn R r I)).map_id (coordPushConstOn R r I ℓ)]
      rfl
    rw [h1]
    simp [SignTorsor.SignTorsorData.eL]
  | cons i L ih =>
    rw [prodE_cons, psiE_factor R r I ℓ x h2 y0, ih]
    simp [SignTorsor.SignTorsorData.eL]

theorem signData_q [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : Lifts x) :
    (signData h2 y0).q = liftsQ := rfl

theorem signData_σ [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : Lifts x) :
    (signData h2 y0).σ = coverSigma := rfl

theorem psiE_stalkQ [IsAlgClosed Ω] (h2 : IsUnit (2 : R)) (y0 : Lifts x)
    (b : stalkB R r I ℓ x) :
    psiE R r I ℓ x ((stalkQ R r I ℓ x).hom b) =
      (signData h2 y0).Phi (ULift (ZMod ℓ)) (phiB R r I ℓ x b) := by
  funext y
  rw [SignTorsor.SignTorsorData.Phi_apply, signData_q, signData_σ, psiE_apply,
    phiB_apply, phiB_apply]
  have h := congrArg (fun f => f.hom b) (stalkQ_comp_compE R r I ℓ x y)
  exact (comp_hom_apply (stalkQ R r I ℓ x) (compE R r I ℓ x y) b).symm.trans h

/-- The stalk of `e_I = coordIdemOn` on `(π_{I*} Λ)_{x ≫ j}`. -/
def idemE (hℓ2 : ℓ ≠ 2) : stalkE R r I ℓ x ⟶ stalkE R r I ℓ x :=
  (smallEtaleStalkAb (x ≫ coordTorusJOn R r I)).map (coordIdemOn R r I ℓ hℓ2)

theorem coordIdemOn_eq_prod (hℓ2 : ℓ ≠ 2) :
    coordIdemOn R r I ℓ hℓ2 = (I.toList.attach.map fun i => factorOn R r I ℓ i.1).prod := by
  unfold coordIdemOn
  congr 1
  change _ = List.map ((factorOn R r I ℓ) ∘ Subtype.val) I.toList.attach
  rw [← List.map_map, List.attach_map_subtype_val]

theorem idemE_eq_prodE (hℓ2 : ℓ ≠ 2) :
    idemE R r I ℓ x hℓ2 = prodE R r I ℓ x I.toList.attach := by
  unfold idemE prodE
  rw [coordIdemOn_eq_prod]

theorem idemE_idem (hℓ2 : ℓ ≠ 2) :
    idemE R r I ℓ x hℓ2 ≫ idemE R r I ℓ x hℓ2 = idemE R r I ℓ x hℓ2 := by
  unfold idemE
  rw [← Functor.map_comp]
  exact congrArg _ (coordIdemOn_idem R r I ℓ hℓ2)

/-- The stalk at `x` of `coordKummerPreOn`, composed with the identification of the stalk of
`j⁻¹ (im e)` with the image of the stalk of `e`. -/
def stalkP (hℓ2 : ℓ ≠ 2) : stalkB R r I ℓ x ⟶ Abelian.image (idemE R r I ℓ x hℓ2) :=
  (smallEtaleStalkAb x).map (coordKummerPreOn R r I ℓ hℓ2) ≫
    (smallEtaleStalkPullbackAbIso (coordTorusJOn R r I) x).hom.app
      (Abelian.image (coordIdemOn R r I ℓ hℓ2)) ≫
    (smallEtaleStalkAbImageIso (x ≫ coordTorusJOn R r I) (coordIdemOn R r I ℓ hℓ2)).hom

theorem stalkP_comp_ι (hℓ2 : ℓ ≠ 2) :
    stalkP R r I ℓ x hℓ2 ≫ Abelian.image.ι (idemE R r I ℓ x hℓ2) =
      stalkQ R r I ℓ x ≫ idemE R r I ℓ x hℓ2 := by
  have nat := (smallEtaleStalkPullbackAbIso (coordTorusJOn R r I) x).hom.naturality
    (Abelian.factorThruImage (coordIdemOn R r I ℓ hℓ2))
  unfold stalkP stalkQ idemE
  rw [coordKummerPreOn_eq, Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  erw [reassoc_of% nat]
  erw [ChowlaDraft.map_factorThruImage_comp_mapImageIso_hom_assoc
    (smallEtaleStalkAb (x ≫ coordTorusJOn R r I))]
  rw [Abelian.image.fac]

theorem stalkUnit_comp_stalkP (hℓ2 : ℓ ≠ 2) :
    stalkUnit R r I ℓ x ≫ stalkP R r I ℓ x hℓ2 = 0 := by
  have h := forget_unit_comp_coordKummerPreOn R r I ℓ hℓ2
  unfold stalkP
  rw [← Category.assoc]
  have h' : stalkUnit R r I ℓ x ≫ (smallEtaleStalkAb x).map (coordKummerPreOn R r I ℓ hℓ2) = 0 := by
    unfold stalkUnit
    erw [← Functor.map_comp]
    erw [h]
    exact Functor.map_zero _ _ _
  rw [h', zero_comp]

theorem phiB_unit (m : ULift (ZMod ℓ)) :
    phiB R r I ℓ x ((stalkUnit R r I ℓ x).hom ((stalkConst R r I ℓ x).inv.hom m)) =
      fun _ => m := by
  funext z
  rw [phiB_apply]
  have h := congrArg (fun f => f.hom ((stalkConst R r I ℓ x).inv.hom m))
    (stalkUnit_comp_compB R r I ℓ x z)
  exact ((comp_hom_apply (stalkUnit R r I ℓ x) (compB R r I ℓ x z) _).symm.trans h).trans
    (iso_hom_inv_apply (stalkConst R r I ℓ x) m)

theorem psiE_idem [IsAlgClosed Ω] (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) (y0 : Lifts x)
    (a : stalkE R r I ℓ x) :
    psiE R r I ℓ x ((idemE R r I ℓ x hℓ2).hom a) =
      (signData h2 y0).eL (Λ := ZMod ℓ) (M := ULift (ZMod ℓ)) (coordHalf ℓ)
        I.toList.attach (psiE R r I ℓ x a) := by
  rw [idemE_eq_prodE]
  exact psiE_prod R r I ℓ x h2 y0 _ a

theorem psiE_stalkP [IsAlgClosed Ω] (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) (y0 : Lifts x)
    (b : stalkB R r I ℓ x) :
    psiE R r I ℓ x ((Abelian.image.ι (idemE R r I ℓ x hℓ2)).hom
      ((stalkP R r I ℓ x hℓ2).hom b)) =
      (signData h2 y0).Phi (ULift (ZMod ℓ)) (phiB R r I ℓ x b) := by
  have h := congrArg (fun f => f.hom b) (stalkP_comp_ι R r I ℓ x hℓ2)
  have h' := (comp_hom_apply (stalkP R r I ℓ x hℓ2) (Abelian.image.ι (idemE R r I ℓ x hℓ2)) b).symm.trans
    (h.trans (comp_hom_apply (stalkQ R r I ℓ x) (idemE R r I ℓ x hℓ2) b))
  rw [h', psiE_idem R r I ℓ x hℓ2 h2 y0, psiE_stalkQ R r I ℓ x h2 y0]
  exact (signData h2 y0).eL_apply_of_mem (two_mul_coordHalf ℓ hℓ2) _
    ((signData h2 y0).Phi_mem_antiInv _)

/-- **The stalk of the cokernel map is an isomorphism**, in fibre coordinates (sign-torsor
algebra). -/
theorem isIso_stalk_desc (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R)) (y0 : Lifts x) :
    IsIso (cokernel.desc (stalkUnit R r I ℓ x) (stalkP R r I ℓ x hℓ2)
      (stalkUnit_comp_stalkP R r I ℓ x hℓ2)) := by
  classical
  haveI : Fintype {i // i ∈ I.toList} := Fintype.ofFinite _
  have hP := psiE_stalkP R r I ℓ x hℓ2 h2 y0
  have he := psiE_idem R r I ℓ x hℓ2 h2 y0
  have hh := two_mul_coordHalf ℓ hℓ2
  generalize signData h2 y0 = D at hP he
  generalize coordHalf ℓ = h at hP he hh
  exact isIso_cokernel_desc_of_signTorsor D (Λ := ZMod ℓ)
    (M := ULift (ZMod ℓ)) (h := h) hh I.toList.attach
    (fun i => List.mem_attach _ i)
    (stalkUnit R r I ℓ x) (idemE R r I ℓ x hℓ2) (idemE_idem R r I ℓ x hℓ2)
    (stalkP R r I ℓ x hℓ2) (stalkUnit_comp_stalkP R r I ℓ x hℓ2)
    (phiB R r I ℓ x) (phiB R r I ℓ x).bijective (psiE R r I ℓ x)
    (psiE R r I ℓ x).bijective (map_zero _)
    (fun m => ⟨_, phiB_unit R r I ℓ x m⟩) hP he

/-- The map `S.map coordKummerPreOn` composed with the (isomorphic) identification gives
`stalkP`, so the two `cokernel.desc`s differ by an isomorphism. -/
theorem desc_stalkP_eq (hℓ2 : ℓ ≠ 2) :
    cokernel.desc (stalkUnit R r I ℓ x) (stalkP R r I ℓ x hℓ2)
      (stalkUnit_comp_stalkP R r I ℓ x hℓ2) =
    cokernel.desc (stalkUnit R r I ℓ x) ((smallEtaleStalkAb x).map (coordKummerPreOn R r I ℓ hℓ2))
      (by
        have h := forget_unit_comp_coordKummerPreOn R r I ℓ hℓ2
        unfold stalkUnit
        erw [← Functor.map_comp]
        erw [h]
        exact Functor.map_zero _ _ _) ≫
    ((smallEtaleStalkPullbackAbIso (coordTorusJOn R r I) x).hom.app
        (Abelian.image (coordIdemOn R r I ℓ hℓ2)) ≫
      (smallEtaleStalkAbImageIso (x ≫ coordTorusJOn R r I) (coordIdemOn R r I ℓ hℓ2)).hom) := by
  refine coequalizer.hom_ext ?_
  simp [stalkP]
  erw [cokernel.π_desc_assoc]
  rfl

end Idem

section Main

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Stalk computation** (`I`-version, alternative proof): `coordKummerMapOn` is an isomorphism
on every geometric stalk. -/
theorem isIso_stalk_coordKummerMapOn' (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R))
    (x : GeometricPoint (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))) :
    IsIso ((smallEtaleStalkAb x.hom).map (coordKummerMapOn R r I ℓ hℓ2)) := by
  obtain ⟨y0, hy0⟩ := exists_lift_coordTorusSqHomOn (R := R) (r := r) (I := I) x.hom
  have key := isIso_stalk_desc R r I ℓ x.hom hℓ2 h2 ⟨y0, hy0⟩
  have e := desc_stalkP_eq R r I ℓ x.hom hℓ2
  rw [e] at key
  haveI h1 : IsIso ((smallEtaleStalkPullbackAbIso (coordTorusJOn R r I) x.hom).hom.app
        (Abelian.image (coordIdemOn R r I ℓ hℓ2))) :=
    inferInstanceAs (IsIso ((smallEtaleStalkPullbackAbIso (coordTorusJOn R r I) x.hom).app
        (Abelian.image (coordIdemOn R r I ℓ hℓ2))).hom)
  haveI h2' : IsIso (smallEtaleStalkAbImageIso (x.hom ≫ coordTorusJOn R r I)
      (coordIdemOn R r I ℓ hℓ2)).hom :=
    Iso.isIso_hom _
  haveI hg : IsIso ((smallEtaleStalkPullbackAbIso (coordTorusJOn R r I) x.hom).hom.app
        (Abelian.image (coordIdemOn R r I ℓ hℓ2)) ≫
      (smallEtaleStalkAbImageIso (x.hom ≫ coordTorusJOn R r I)
        (coordIdemOn R r I ℓ hℓ2)).hom) := inferInstance
  have hmap := ((@isIso_comp_right_iff _ _ _ _ _ _ _ hg).1 key)
  haveI : (etaleModuleForgetAb (ZMod ℓ)
      (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  unfold coordKummerMapOn
  exact (isIso_smallEtaleStalkAb_map_iso_comp_cokernel_desc_iff x.hom _
    (coordKummerPreOn R r I ℓ hℓ2) (forget_unit_comp_coordKummerPreOn R r I ℓ hℓ2)
    (PreservesCokernel.iso (etaleModuleForgetAb (ZMod ℓ)
      (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))) (coordKummerUnitOn R r I ℓ))).2
    hmap

end Main

end ChowlaDraft.Pencil.CoordSquareOnStalkAlt

namespace ChowlaDraft.Pencil

/-- **Stalkwise bijectivity of `coordKummerMapOn`** (alternative proof, same statement as
`isIso_stalk_coordKummerMapOn`). -/
theorem isIso_stalk_coordKummerMapOn' (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (h2 : IsUnit (2 : R))
    (x : GeometricPoint (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))) :
    IsIso ((smallEtaleStalkAb x.hom).map (coordKummerMapOn R r I ℓ hℓ2)) :=
  CoordSquareOnStalkAlt.isIso_stalk_coordKummerMapOn' R r I ℓ hℓ2 h2 x

end ChowlaDraft.Pencil
