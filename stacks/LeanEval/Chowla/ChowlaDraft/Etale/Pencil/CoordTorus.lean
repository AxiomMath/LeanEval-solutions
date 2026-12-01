module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ULABase
public import LeanEval.Chowla.ChowlaDraft.Etale.OldEnd
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.DeckAction
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ConstPullback
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheafGeneral
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.StalkwiseCriterion

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The idempotent `e` on `π_*Λ` (`π` = coordinatewise squaring) and its image on the torus

Moved from `CoordSquareRetract.lean`: the idempotent `e = ∏ (1 - s_i)/2` of `π_*Λ`
and the torus identification `j⁻¹ (im e) ≅ kummerSheafN ℓ (x₁⋯x_r)`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

universe u

namespace ChowlaDraft.Pencil

section Idempotent

/-- A list of pairwise commuting idempotents has idempotent product. -/
theorem list_prod_mul_self_of_idempotent {A : Type*} [Monoid A] (l : List A)
    (hid : ∀ a ∈ l, a * a = a) (hc : l.Pairwise Commute) : l.prod * l.prod = l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hc
    simp only [List.mem_cons, forall_eq_or_imp] at hid
    have hP : Commute a l.prod := Commute.list_prod_right _ _ fun b hb => hc.1 b hb
    have := ih hid.2 hc.2
    rw [List.prod_cons, mul_assoc, ← mul_assoc l.prod, ← hP.eq, mul_assoc, this,
      ← mul_assoc, hid.1]

/-- **Idempotent from commuting involutions.** In a ring `A`, if `s_i` are commuting involutions and
`h` is central with `2h = 1`, then `∏ (1 - s_i) h` is idempotent. -/
theorem prod_one_sub_mul_idempotent {A : Type*} [Ring A] {r : ℕ} (s : Fin r → A)
    (hs : ∀ i, s i * s i = 1) (hc : ∀ i j, Commute (s i) (s j)) (h : A) (h2 : h + h = 1)
    (hh : ∀ a, Commute h a) :
    ((List.finRange r).map fun i => (1 - s i) * h).prod *
      ((List.finRange r).map fun i => (1 - s i) * h).prod =
    ((List.finRange r).map fun i => (1 - s i) * h).prod := by
  refine list_prod_mul_self_of_idempotent _ ?_ ?_
  · intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    have h1 : (1 - s i) * (1 - s i) = (1 - s i) + (1 - s i) := by
      have := hs i
      noncomm_ring
      rw [this]; abel
    calc (1 - s i) * h * ((1 - s i) * h) = (1 - s i) * (1 - s i) * (h * h) := by
          rw [mul_assoc, ← mul_assoc h, (hh (1 - s i)).eq, mul_assoc, ← mul_assoc]
      _ = (1 - s i) * h := by
          rw [h1]
          have : ((1 - s i) + (1 - s i)) * (h * h) = (1 - s i) * ((h + h) * h) := by
            simp only [add_mul, mul_add, mul_assoc]
          rw [this, h2, one_mul]
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange r).imp ?_
    intro i j _
    have h3 : Commute (1 - s i) (1 - s j) := by
      simp only [Commute, SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, (hc i j).eq]
      abel
    exact Commute.mul_right (h3.mul_left (hh (1 - s j)))
      (((hh (1 - s i)).symm).mul_left (Commute.refl h))

end Idempotent

section CoordIdempotent

variable (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ)

/-- `π_* Λ` for `π = coordSquare` and `Λ = ℤ/ℓ`. -/
abbrev coordPushConst : Sheaf (Spec (CommRingCat.of (MvPolynomial (Fin r) R))).smallEtaleTopology Ab.{u + 1} :=
  (smallEtalePushforwardAb (coordSquare R r)).obj
    ((constantSheaf (Scheme.smallEtaleTopology _) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))))

theorem natCast_eq_zero_coordPushConst : ((ℓ : ℕ) : OldEnd (coordPushConst R r ℓ)) = 0 := by
  have : (ℓ : OldEnd (coordPushConst R r ℓ)) = (ℓ : ℕ) • 𝟙 (coordPushConst R r ℓ) := by
    rw [← nsmul_one]; rfl
  rw [this]
  let G := (constantSheaf (Scheme.smallEtaleTopology (Spec (CommRingCat.of (MvPolynomial (Fin r) R)))) Ab.{u + 1}) ⋙
    smallEtalePushforwardAb (coordSquare R r)
  have hM : (ℓ : ℕ) • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) = 0 := by
    ext x
    simp [AddCommGrpCat.hom_nsmul]
  have := congrArg G.map hM
  rw [Functor.map_nsmul, G.map_id, G.map_zero] at this
  exact this

/-- The involution `s_i` as an element of `End (π_*Λ)`. -/
def coordSign (i : Fin r) : OldEnd (coordPushConst R r ℓ) :=
  signAct R r i (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))

/-- The idempotent `e = ∏ (1 - s_i)/2` of `π_*Λ`. -/
def coordIdem (hℓ2 : ℓ ≠ 2) [Fact ℓ.Prime] : OldEnd (coordPushConst R r ℓ) :=
  ((List.finRange r).map fun i => (1 - coordSign R r ℓ i) *
    (-(((ℓ - 1) / 2 : ℕ) : OldEnd (coordPushConst R r ℓ)))).prod

theorem coordIdem_idem (hℓ2 : ℓ ≠ 2) [Fact ℓ.Prime] :
    coordIdem R r ℓ hℓ2 * coordIdem R r ℓ hℓ2 = coordIdem R r ℓ hℓ2 := by
  obtain ⟨k, hk⟩ := (Fact.out : ℓ.Prime).eq_two_or_odd'.resolve_left hℓ2
  unfold coordIdem
  refine prod_one_sub_mul_idempotent (A := OldEnd (coordPushConst R r ℓ))
    (coordSign R r ℓ) ?_ ?_ _ ?_ ?_
  · intro i; exact signAct_signAct R r i _
  · intro i j; exact (signAct_comm R r j i _)
  · have h0 := natCast_eq_zero_coordPushConst R r ℓ
    have : ((ℓ - 1) / 2 : ℕ) = k := by omega
    rw [this]
    have : (ℓ : OldEnd (coordPushConst R r ℓ)) = 2 * k + 1 := by rw [hk]; push_cast; rfl
    rw [h0] at this
    show -(k : OldEnd (coordPushConst R r ℓ)) + -(k : OldEnd (coordPushConst R r ℓ)) = 1
    have h1 : 2 * (k : OldEnd (coordPushConst R r ℓ)) + 1 = 0 := this.symm
    calc -(k : OldEnd (coordPushConst R r ℓ)) + -(k : OldEnd (coordPushConst R r ℓ))
        = -(2 * (k : OldEnd (coordPushConst R r ℓ))) := by noncomm_ring
      _ = 1 := (eq_neg_of_add_eq_zero_right h1).symm
  · intro a; exact ((Nat.cast_commute _ a).neg_left).symm.symm

end CoordIdempotent

section KummerMap

variable (R : Type u) [CommRing R] (r : ℕ) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The cover `ρ : y² = x₁⋯x_r` of the torus. -/
abbrev coordKummerCover :=
  ChowlaDraft.QuadraticCover.coverHom
    (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r))

/-- The adjunction `ρ⁻¹ ⊣ ρ_*` for `ℤ/ℓ`-modules on the torus. -/
abbrev coordKummerAdj :=
  etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (coordKummerCover R r)

/-- The constant sheaf `ℤ/ℓ` on the torus. -/
abbrev coordKummerConst :=
  ChowlaAndTwinPrimeOverFqT.constSheafN.{u} ℓ (Spec (CommRingCat.of (coordTorus R r)))

/-- The unit `Λ ⟶ ρ_* ρ⁻¹ Λ` over the torus, whose cokernel is `kummerSheafN`. -/
abbrev coordKummerUnit :=
  (coordKummerAdj R r ℓ).unit.app (coordKummerConst R r ℓ)

/-! ### The squaring map of the torus and the lift `q : 𝔾_m^r → Y` -/

/-- The squaring map `x_i ↦ x_i²` of the torus, as a ring map (`z`-torus `←` `x`-torus). -/
def coordTorusSq : coordTorus R r →+* coordTorus R r :=
  IsLocalization.Away.lift (coordProd R r)
    (g := (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)).comp
      (MvPolynomial.aeval (R := R) fun i => (MvPolynomial.X i) ^ 2).toRingHom)
    (by
      have : (MvPolynomial.aeval (R := R) (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ 2))
          (coordProd R r) = coordProd R r ^ 2 := by
        simp [coordProd, Finset.prod_pow]
      simpa [this] using (isUnit_coordProd R r).pow 2)

lemma coordTorusSq_algebraMap (a : MvPolynomial (Fin r) R) :
    coordTorusSq R r (algebraMap _ _ a) = algebraMap _ (coordTorus R r)
      (MvPolynomial.aeval (R := R) (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ 2) a) :=
  IsLocalization.lift_eq _ _

/-- The root `∏ z_i` of the cover, as an element of the torus. -/
abbrev coordKummerG : coordTorus R r := algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r)

lemma coordTorusSq_coordKummerG : coordTorusSq R r (coordKummerG R r) = coordKummerG R r ^ 2 := by
  rw [coordKummerG, coordTorusSq_algebraMap, ← map_pow]
  congr 1
  simp [coordProd, Finset.prod_pow]

lemma eval₂_coordKummer :
    Polynomial.eval₂ (coordTorusSq R r) (coordKummerG R r)
      (ChowlaDraft.QuadraticCover.poly (coordKummerG R r)) = 0 := by
  unfold ChowlaDraft.QuadraticCover.poly
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    coordTorusSq_coordKummerG, sub_self]

/-- The ring map `A[Y]/(Y² - ∏x_i) ⟶ torus`, `Y ↦ ∏ z_i`, `x_i ↦ z_i²`. -/
def coordKummerLift : ChowlaDraft.QuadraticCover.Ring (coordKummerG R r) →+* coordTorus R r :=
  AdjoinRoot.lift (coordTorusSq R r) (coordKummerG R r) (eval₂_coordKummer R r)

lemma coordKummerLift_algebraMap (a : coordTorus R r) :
    coordKummerLift R r (algebraMap _ _ a) = coordTorusSq R r a :=
  AdjoinRoot.lift_of _

/-- `π_t : 𝔾_m^r ⟶ 𝔾_m^r`, `z ↦ z²`. -/
abbrev coordTorusSqHom : Spec (CommRingCat.of (coordTorus R r)) ⟶ Spec (CommRingCat.of (coordTorus R r)) :=
  Spec.map (CommRingCat.ofHom (coordTorusSq R r))

/-- `q : 𝔾_m^r ⟶ Y`, `z ↦ (z², ∏ z_i)`. -/
abbrev coordKummerQ :
    Spec (CommRingCat.of (coordTorus R r)) ⟶
      Spec (CommRingCat.of (ChowlaDraft.QuadraticCover.Ring (coordKummerG R r))) :=
  Spec.map (CommRingCat.ofHom (coordKummerLift R r))

/-- The deck involution `y ↦ -y` of the cover `Y`. -/
abbrev coordKummerSigma :
    Spec (CommRingCat.of (ChowlaDraft.QuadraticCover.Ring (coordKummerG R r))) ⟶
      Spec (CommRingCat.of (ChowlaDraft.QuadraticCover.Ring (coordKummerG R r))) :=
  Spec.map (CommRingCat.ofHom (ChowlaDraft.QuadraticCover.signAut (G := coordKummerG R r) 1).toRingHom)

lemma coordKummerSigma_comp_cover :
    coordKummerSigma R r ≫ coordKummerCover R r = coordKummerCover R r := by
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  exact (ChowlaDraft.QuadraticCover.signAut (G := coordKummerG R r) 1).commutes a

lemma coordKummerQ_comp_cover :
    coordTorusSqHom R r = coordKummerQ R r ≫ coordKummerCover R r := by
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  exact (coordKummerLift_algebraMap R r a).symm

lemma coordKummer_square :
    coordTorusSqHom R r ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))) =
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))) ≫
        coordSquare R r := by
  rw [← Spec.map_comp, coordSquare, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  exact coordTorusSq_algebraMap R r a

/-- The square `𝔾_m^r → 𝔾_m^r` over `π : 𝔸^r → 𝔸^r` is cartesian. -/
theorem coordKummer_isPullback :
    IsPullback (coordTorusSqHom R r)
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))))
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))))
      (coordSquare R r) := by
  have hf : (MvPolynomial.aeval (R := R) fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ 2)
      (coordProd R r) = coordProd R r * coordProd R r := by
    simp only [coordProd, map_prod, MvPolynomial.aeval_X, Finset.prod_pow]
    ring
  haveI : IsLocalization.Away
      ((MvPolynomial.aeval (R := R) fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ 2).toRingHom
        (coordProd R r)) (coordTorus R r) := by
    change IsLocalization.Away ((MvPolynomial.aeval (R := R) fun i : Fin r =>
      (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ 2) (coordProd R r)) (coordTorus R r)
    rw [hf]
    exact IsLocalization.Away.mul_of_isUnit' (S := coordTorus R r) _ _ (isUnit_coordProd R r)
  have hpo := CommRingCat.isPushout_of_isLocalization
    (MvPolynomial.aeval (R := R) fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ 2).toRingHom
    (coordTorusSq R r) (RingHom.ext fun a => coordTorusSq_algebraMap R r a) (Submonoid.powers (coordProd R r)) (Rₘ := coordTorus R r)
      (Sₘ := coordTorus R r)
  exact (isPullback_SpecMap_of_isPushout _ _ _ _ hpo).flip

/-- The open immersion `𝔾_m^r ⟶ 𝔸^r`. -/
abbrev coordTorusJ : Spec (CommRingCat.of (coordTorus R r)) ⟶
    Spec (CommRingCat.of (MvPolynomial (Fin r) R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))

/-- **Finite base change** `j⁻¹ π_* ≅ π_{t*} j⁻¹` for the cartesian square
`𝔾_m^r → 𝔸^r` over `π` (Stacks 0959). -/
def coordBaseChange :
    smallEtalePushforwardAb (coordSquare R r) ⋙ smallEtalePullbackAb (coordTorusJ R r) ≅
      smallEtalePullbackAb (coordTorusJ R r) ⋙ smallEtalePushforwardAb (coordTorusSqHom R r) :=
  haveI : IsFinite (coordSquare R r) := isFinite_coordSquare R r
  haveI := isIso_smallEtaleBaseChangeAb_of_isFinite (coordTorusJ R r) (coordSquare R r)
    (coordTorusSqHom R r) (coordTorusJ R r) (coordKummer_isPullback R r)
  asIso (smallEtaleBaseChangeAb (coordTorusJ R r) (coordSquare R r) (coordTorusSqHom R r)
    (coordTorusJ R r) (coordKummer_isPullback R r).w)

/-- `π_{t*} const ⟶ j⁻¹ π_* const`: the inverse of base change, after `j⁻¹ const ≅ const`. -/
def coordBaseChangeInv :
    (smallEtalePushforwardAb (coordTorusSqHom R r)).obj
        (constAb (Spec (CommRingCat.of (coordTorus R r))) (zmodAb ℓ)) ⟶
      (smallEtalePullbackAb (coordTorusJ R r)).obj ((smallEtalePushforwardAb (coordSquare R r)).obj
        (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))) :=
  (smallEtalePushforwardAb (coordTorusSqHom R r)).map
      (constPullbackIso (coordTorusJ R r) (smallEtaleAdjunctionAb (coordTorusJ R r)) (zmodAb ℓ)).inv ≫
    ((coordBaseChange R r).app (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
      (zmodAb ℓ))).inv

/-- The two sections `q`, `q ≫ σ` of `ρ`-lifts differ by the deck involution. -/
lemma coordTorusSqHom_eq_comp_sigma :
    coordTorusSqHom R r = (coordKummerQ R r ≫ coordKummerSigma R r) ≫ coordKummerCover R r := by
  rw [Category.assoc, coordKummerSigma_comp_cover]; exact coordKummerQ_comp_cover R r

/-- The canonical map `ρ_*ρ⁻¹Λ ⟶ ρ_*q_*Λ ≅ j⁻¹ π_*Λ ⟶ j⁻¹ im e`, where the first map is
`ρ_*(Λ_Y → q_*Λ_{𝔾_m^r})` minus its twist by the deck involution `σ` of `ρ`
(so that it kills the unit; for `r = 0` it is the difference map `Λ² → Λ`). -/
def coordKummerPre (hℓ2 : ℓ ≠ 2) :
    (etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r)))).obj
        ((etaleModuleDirectImage (ZMod ℓ) (coordKummerCover R r)).obj
          ((etaleModuleInverseImage (ZMod ℓ) (coordKummerCover R r)).obj (coordKummerConst R r ℓ))) ⟶
    (smallEtalePullbackAb
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))))).obj
      (Abelian.image (coordIdem R r ℓ hℓ2)) :=
  (smallEtalePushforwardAb (coordKummerCover R r)).map (forgetInvImageIso ℓ (coordKummerCover R r)).hom ≫
    pushConstSub (coordKummerQ R r) (coordKummerQ R r ≫ coordKummerSigma R r) (coordKummerCover R r)
        (coordTorusSqHom R r) (coordKummerQ_comp_cover R r) (coordTorusSqHom_eq_comp_sigma R r)
        (zmodAb ℓ) ≫
    coordBaseChangeInv R r ℓ ≫
    (smallEtalePullbackAb (coordTorusJ R r)).map (Abelian.factorThruImage (coordIdem R r ℓ hℓ2))

/-- `e` kills the unit, so `coordKummerPre` kills `Λ`. -/
theorem forget_unit_comp_coordKummerPre (hℓ2 : ℓ ≠ 2) :
    (etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r)))).map
      (coordKummerUnit R r ℓ) ≫ coordKummerPre R r ℓ hℓ2 = 0 := by
  have h := forget_unit_forgetInvImageIso ℓ (coordKummerCover R r)
  have h2 := deckTheta_comp_pushConstSub (coordKummerQ R r) (coordKummerQ R r ≫ coordKummerSigma R r)
    (coordKummerCover R r) (coordTorusSqHom R r) (coordKummerQ_comp_cover R r)
    (coordTorusSqHom_eq_comp_sigma R r) (zmodAb ℓ)
  unfold coordKummerPre
  refine (Category.assoc _ _ _).symm.trans ?_
  erw [h]
  rw [Category.assoc, ← Category.assoc (deckTheta _ _), h2]
  simp

/-- The map `kummerSheafN → j⁻¹ im e`, descended from `coordKummerPre`. -/
def coordKummerMap (hℓ2 : ℓ ≠ 2) :
    (etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r)))).obj
          (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ
            (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordProd R r))) ⟶
        (smallEtalePullbackAb
          (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))))).obj
          (Abelian.image (coordIdem R r ℓ hℓ2)) :=
  haveI : (etaleModuleForgetAb (ZMod ℓ) (Spec (CommRingCat.of (coordTorus R r)))).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  (PreservesCokernel.iso _ (coordKummerUnit R r ℓ)).hom ≫
    cokernel.desc _ (coordKummerPre R r ℓ hℓ2) (forget_unit_comp_coordKummerPre R r ℓ hℓ2)

end KummerMap

end ChowlaDraft.Pencil
