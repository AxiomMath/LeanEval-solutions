module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordSquareRetract
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.ConstPullback

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The Kummer map `kummerSheafN → j_I⁻¹ im e_I` (squaring of the `I`-coordinates)

The `I`-version of the construction of `CoordTorus.lean`: the idempotent `e_I` of
`π_{I*} Λ`, the cover `ρ : y² = ∏_I x_i` of the `I`-torus with its deck involution, the squaring
map of the torus, the base change isomorphism and the map `coordKummerMapOn : kummerSheafN → j_I⁻¹ im e_I`.
The stalkwise bijectivity of `coordKummerMapOn` is proved in `CoordSquareOnStalk.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

universe u

namespace ChowlaDraft.Pencil

theorem pairwise_of_all {α : Type*} {R : α → α → Prop} (h : ∀ a b, R a b) (l : List α) :
    l.Pairwise R := by
  induction l with
  | nil => simp
  | cons a l ih => exact List.pairwise_cons.2 ⟨fun b _ => h a b, ih⟩

/-- **Idempotent from commuting involutions, over an arbitrary list.** -/
theorem list_prod_one_sub_mul_idempotent {A : Type*} [Ring A] {ι : Type*} (l : List ι) (s : ι → A)
    (hs : ∀ i, s i * s i = 1) (hc : ∀ i j, Commute (s i) (s j)) (h : A) (h2 : h + h = 1)
    (hh : ∀ a, Commute h a) :
    (l.map fun i => (1 - s i) * h).prod * (l.map fun i => (1 - s i) * h).prod =
      (l.map fun i => (1 - s i) * h).prod := by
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
    refine pairwise_of_all (fun i j => ?_) l
    have h3 : Commute (1 - s i) (1 - s j) := by
      simp only [Commute, SemiconjBy, mul_sub, sub_mul, mul_one, one_mul, (hc i j).eq]
      abel
    exact Commute.mul_right (h3.mul_left (hh (1 - s j)))
      (((hh (1 - s i)).symm).mul_left (Commute.refl h))

section CoordSignOn

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r))

open scoped Classical in
/-- `σ_i ≫ π_I = π_I` for `i ∈ I`. -/
theorem signChange_comp_coordSquareOn {i : Fin r} (hi : i ∈ I) :
    signChange R r i ≫ coordSquareOn R r I = coordSquareOn R r I := by
  unfold signChange coordSquareOn
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext ?_
  refine RingHom.ext fun a => ?_
  have : (signAlgHom R r i).comp (MvPolynomial.aeval (R := R)
      (fun i : Fin r => if i ∈ I then (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ 2
        else MvPolynomial.X i)) = MvPolynomial.aeval (R := R)
      (fun i : Fin r => if i ∈ I then (MvPolynomial.X i : MvPolynomial (Fin r) R) ^ 2
        else MvPolynomial.X i) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    by_cases h : j = i
    · subst h; simp [signAlgHom_apply, hi, neg_sq]
    · by_cases hj : j ∈ I <;> simp [signAlgHom_apply, h, hj]
  exact congrArg (fun φ => φ a) this

open scoped Classical in
/-- The involution `s_i` of `π_{I*} const M` for `i ∈ I`, and the identity for `i ∉ I`. -/
def signActOn (i : Fin r) (M : AddCommGrpCat.{u + 1}) :
    (smallEtalePushforwardAb (coordSquareOn R r I)).obj
      (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) M) ⟶
    (smallEtalePushforwardAb (coordSquareOn R r I)).obj
      (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) M) :=
  if hi : i ∈ I then
    deckAct (coordSquareOn R r I) (signChange R r i) (signChange_comp_coordSquareOn R r I hi) M
  else 𝟙 _

theorem signActOn_signActOn (i : Fin r) (M : AddCommGrpCat.{u + 1}) :
    signActOn R r I i M ≫ signActOn R r I i M = 𝟙 _ := by
  unfold signActOn
  by_cases hi : i ∈ I
  · simp only [hi, dite_true]
    have := deckAct_comp (coordSquareOn R r I) (signChange R r i) (signChange R r i) (𝟙 _)
      (signChange_comp_self R r i).symm (signChange_comp_coordSquareOn R r I hi)
      (signChange_comp_coordSquareOn R r I hi) (by simp) M
    rw [deckAct_id] at this
    exact this.symm
  · simp [hi]

theorem signActOn_comm (i j : Fin r) (M : AddCommGrpCat.{u + 1}) :
    signActOn R r I i M ≫ signActOn R r I j M = signActOn R r I j M ≫ signActOn R r I i M := by
  unfold signActOn
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp only [hi, hj, dite_true, dite_false,
    Category.id_comp, Category.comp_id]
  have h1 := deckAct_comp (coordSquareOn R r I) (signChange R r i) (signChange R r j)
    (signChange R r i ≫ signChange R r j) rfl (signChange_comp_coordSquareOn R r I hi)
    (signChange_comp_coordSquareOn R r I hj)
    (by simp [signChange_comp_coordSquareOn R r I hi, signChange_comp_coordSquareOn R r I hj]) M
  have h2 := deckAct_comp (coordSquareOn R r I) (signChange R r j) (signChange R r i)
    (signChange R r i ≫ signChange R r j) (signChange_comm R r i j)
    (signChange_comp_coordSquareOn R r I hj) (signChange_comp_coordSquareOn R r I hi)
    (by simp [signChange_comp_coordSquareOn R r I hi, signChange_comp_coordSquareOn R r I hj]) M
  exact h2.symm.trans h1

end CoordSignOn

section CoordIdempotentOn

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ)

/-- `π_{I*} Λ` for `Λ = ℤ/ℓ`. -/
abbrev coordPushConstOn : Sheaf (Spec (CommRingCat.of (MvPolynomial (Fin r) R))).smallEtaleTopology
    Ab.{u + 1} :=
  (smallEtalePushforwardAb (coordSquareOn R r I)).obj
    ((constantSheaf (Scheme.smallEtaleTopology _) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))))

theorem natCast_eq_zero_coordPushConstOn : ((ℓ : ℕ) : OldEnd (coordPushConstOn R r I ℓ)) = 0 := by
  have : (ℓ : OldEnd (coordPushConstOn R r I ℓ)) = (ℓ : ℕ) • 𝟙 (coordPushConstOn R r I ℓ) := by
    rw [← nsmul_one]; rfl
  rw [this]
  let G := (constantSheaf (Scheme.smallEtaleTopology
      (Spec (CommRingCat.of (MvPolynomial (Fin r) R)))) Ab.{u + 1}) ⋙
    smallEtalePushforwardAb (coordSquareOn R r I)
  have hM : (ℓ : ℕ) • 𝟙 (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ))) = 0 := by
    ext x
    simp [AddCommGrpCat.hom_nsmul]
  have := congrArg G.map hM
  rw [Functor.map_nsmul, G.map_id, G.map_zero] at this
  exact this

/-- The involution `s_i` as an element of `End (π_{I*}Λ)`. -/
def coordSignOn (i : Fin r) : OldEnd (coordPushConstOn R r I ℓ) :=
  signActOn R r I i (AddCommGrpCat.of (ULift.{u + 1} (ZMod ℓ)))

/-- The idempotent `e_I = ∏_{i∈I} (1 - s_i)/2` of `π_{I*}Λ`. -/
def coordIdemOn (hℓ2 : ℓ ≠ 2) [Fact ℓ.Prime] : OldEnd (coordPushConstOn R r I ℓ) :=
  (I.toList.map fun i => (1 - coordSignOn R r I ℓ i) *
    (-(((ℓ - 1) / 2 : ℕ) : OldEnd (coordPushConstOn R r I ℓ)))).prod

theorem coordIdemOn_idem (hℓ2 : ℓ ≠ 2) [Fact ℓ.Prime] :
    coordIdemOn R r I ℓ hℓ2 * coordIdemOn R r I ℓ hℓ2 = coordIdemOn R r I ℓ hℓ2 := by
  obtain ⟨k, hk⟩ := (Fact.out : ℓ.Prime).eq_two_or_odd'.resolve_left hℓ2
  unfold coordIdemOn
  refine list_prod_one_sub_mul_idempotent (A := OldEnd (coordPushConstOn R r I ℓ)) _
    (coordSignOn R r I ℓ) ?_ ?_ _ ?_ ?_
  · intro i; exact signActOn_signActOn R r I i _
  · intro i j; exact (signActOn_comm R r I j i _)
  · have h0 := natCast_eq_zero_coordPushConstOn R r I ℓ
    have : ((ℓ - 1) / 2 : ℕ) = k := by omega
    rw [this]
    have : (ℓ : OldEnd (coordPushConstOn R r I ℓ)) = 2 * k + 1 := by rw [hk]; push_cast; rfl
    rw [h0] at this
    show -(k : OldEnd (coordPushConstOn R r I ℓ)) + -(k : OldEnd (coordPushConstOn R r I ℓ)) = 1
    have h1 : 2 * (k : OldEnd (coordPushConstOn R r I ℓ)) + 1 = 0 := this.symm
    calc -(k : OldEnd (coordPushConstOn R r I ℓ)) + -(k : OldEnd (coordPushConstOn R r I ℓ))
        = -(2 * (k : OldEnd (coordPushConstOn R r I ℓ))) := by noncomm_ring
      _ = 1 := (eq_neg_of_add_eq_zero_right h1).symm
  · intro a; exact ((Nat.cast_commute _ a).neg_left).symm.symm

end CoordIdempotentOn

section KummerMapOn

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The cover `ρ : y² = ∏_I x_i` of the `I`-torus. -/
abbrev coordKummerCoverOn :=
  ChowlaDraft.QuadraticCover.coverHom
    (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
      (coordProdOn R r I))

/-- The adjunction `ρ⁻¹ ⊣ ρ_*` for `ℤ/ℓ`-modules on the `I`-torus. -/
abbrev coordKummerAdjOn :=
  etaleModuleInverseImageAdj.{u, 0} (ZMod ℓ) (coordKummerCoverOn R r I)

/-- The constant sheaf `ℤ/ℓ` on the `I`-torus. -/
abbrev coordKummerConstOn :=
  ChowlaAndTwinPrimeOverFqT.constSheafN.{u} ℓ
    (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))

/-- The unit `Λ ⟶ ρ_* ρ⁻¹ Λ` over the `I`-torus, whose cokernel is `kummerSheafN`. -/
abbrev coordKummerUnitOn :=
  (coordKummerAdjOn R r I ℓ).unit.app (coordKummerConstOn R r I ℓ)

/-! ### The squaring map of the `I`-torus and the lift `q_I : U → Y` -/

/-- The ring map `π_I` as an algebra hom. -/
abbrev coordSqAlgHom : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R :=
  open scoped Classical in
  MvPolynomial.aeval (R := R) fun i => if i ∈ I then (MvPolynomial.X i) ^ 2 else MvPolynomial.X i

lemma coordSqAlgHom_coordProdOn : coordSqAlgHom R r I (coordProdOn R r I) = coordProdOn R r I ^ 2 := by
  classical
  simp only [coordProdOn, map_prod, MvPolynomial.aeval_X, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i hi => by simp [hi]

/-- The squaring map `z_i ↦ z_i²` (`i ∈ I`) of the `I`-torus. -/
def coordTorusSqOn : Localization.Away (coordProdOn R r I) →+* Localization.Away (coordProdOn R r I) :=
  IsLocalization.Away.lift (coordProdOn R r I)
    (g := (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))).comp
      (coordSqAlgHom R r I).toRingHom)
    (by
      show IsUnit (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
        (coordSqAlgHom R r I (coordProdOn R r I)))
      rw [coordSqAlgHom_coordProdOn, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (coordProdOn R r I))
          (coordProdOn R r I)).pow 2)

lemma coordTorusSqOn_algebraMap (a : MvPolynomial (Fin r) R) :
    coordTorusSqOn R r I (algebraMap _ _ a) =
      algebraMap _ (Localization.Away (coordProdOn R r I)) (coordSqAlgHom R r I a) :=
  IsLocalization.lift_eq _ _

/-- The root `∏_I z_i` of the cover, as an element of the `I`-torus. -/
abbrev coordKummerGOn : Localization.Away (coordProdOn R r I) :=
  algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I)) (coordProdOn R r I)

lemma coordTorusSqOn_coordKummerGOn :
    coordTorusSqOn R r I (coordKummerGOn R r I) = coordKummerGOn R r I ^ 2 := by
  rw [coordKummerGOn, coordTorusSqOn_algebraMap, ← map_pow, coordSqAlgHom_coordProdOn]

lemma eval₂_coordKummerOn :
    Polynomial.eval₂ (coordTorusSqOn R r I) (coordKummerGOn R r I)
      (ChowlaDraft.QuadraticCover.poly (coordKummerGOn R r I)) = 0 := by
  unfold ChowlaDraft.QuadraticCover.poly
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    coordTorusSqOn_coordKummerGOn, sub_self]

/-- The ring map `A[Y]/(Y² - ∏_I x_i) ⟶ torus`, `Y ↦ ∏_I z_i`, `x_i ↦ z_i²`. -/
def coordKummerLiftOn :
    ChowlaDraft.QuadraticCover.Ring (coordKummerGOn R r I) →+*
      Localization.Away (coordProdOn R r I) :=
  AdjoinRoot.lift (coordTorusSqOn R r I) (coordKummerGOn R r I) (eval₂_coordKummerOn R r I)

lemma coordKummerLiftOn_algebraMap (a : Localization.Away (coordProdOn R r I)) :
    coordKummerLiftOn R r I (algebraMap _ _ a) = coordTorusSqOn R r I a :=
  AdjoinRoot.lift_of _

/-- `π_t : U ⟶ U`, `z ↦ (z_I², z_{Iᶜ})`. -/
abbrev coordTorusSqHomOn : Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))) ⟶
    Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))) :=
  Spec.map (CommRingCat.ofHom (coordTorusSqOn R r I))

/-- `q_I : U ⟶ Y`, `z ↦ (z_I², ∏_I z_i, z_{Iᶜ})`. -/
abbrev coordKummerQOn :
    Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))) ⟶
      Spec (CommRingCat.of (ChowlaDraft.QuadraticCover.Ring (coordKummerGOn R r I))) :=
  Spec.map (CommRingCat.ofHom (coordKummerLiftOn R r I))

/-- The deck involution `y ↦ -y` of the cover. -/
abbrev coordKummerSigmaOn :
    Spec (CommRingCat.of (ChowlaDraft.QuadraticCover.Ring (coordKummerGOn R r I))) ⟶
      Spec (CommRingCat.of (ChowlaDraft.QuadraticCover.Ring (coordKummerGOn R r I))) :=
  Spec.map (CommRingCat.ofHom
    (ChowlaDraft.QuadraticCover.signAut (G := coordKummerGOn R r I) 1).toRingHom)

lemma coordKummerSigmaOn_comp_cover :
    coordKummerSigmaOn R r I ≫ coordKummerCoverOn R r I = coordKummerCoverOn R r I := by
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  exact (ChowlaDraft.QuadraticCover.signAut (G := coordKummerGOn R r I) 1).commutes a

lemma coordKummerQOn_comp_cover :
    coordTorusSqHomOn R r I = coordKummerQOn R r I ≫ coordKummerCoverOn R r I := by
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  exact (coordKummerLiftOn_algebraMap R r I a).symm

open scoped Classical in
lemma coordKummerOn_square :
    coordTorusSqHomOn R r I ≫ Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I)))) =
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I)))) ≫ coordSquareOn R r I := by
  rw [← Spec.map_comp, coordSquareOn, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  exact coordTorusSqOn_algebraMap R r I a

lemma coordTorusSqHomOn_eq_comp_sigma :
    coordTorusSqHomOn R r I = (coordKummerQOn R r I ≫ coordKummerSigmaOn R r I) ≫
      coordKummerCoverOn R r I := by
  rw [Category.assoc, coordKummerSigmaOn_comp_cover]; exact coordKummerQOn_comp_cover R r I

omit [Fact ℓ.Prime] in
/-- Localizing at `p ^ (n + 1)` is the same as localizing at `p`. -/
theorem isLocalization_powers_pow {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : R)
    (n : ℕ) [IsLocalization.Away p S] : IsLocalization (Submonoid.powers (p ^ (n + 1))) S := by
  have h1 : IsLocalization (Submonoid.powers p) (Localization.Away (p ^ (n + 1))) := by
    refine IsLocalization.of_le_of_exists_dvd (Submonoid.powers (p ^ (n + 1))) _ ?_ ?_
    · rintro _ ⟨k, rfl⟩
      exact ⟨(n + 1) * k, by simp only [pow_mul]⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨_, ⟨k, rfl⟩, by
        simp only [← pow_mul]; exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ n.succ_pos)⟩
  let e := IsLocalization.algEquiv (Submonoid.powers p) (Localization.Away (p ^ (n + 1))) S
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (p ^ (n + 1))) e

/-- The squaring square of the `I`-torus is a pushout of rings. -/
lemma coordKummerOn_isPushout :
    IsPushout (CommRingCat.ofHom (coordSqAlgHom R r I).toRingHom)
      (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I))))
      (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I))))
      (CommRingCat.ofHom (coordTorusSqOn R r I)) := by
  haveI : IsLocalization ((Submonoid.powers (coordProdOn R r I)).map
      (coordSqAlgHom R r I).toRingHom) (Localization.Away (coordProdOn R r I)) := by
    rw [Submonoid.map_powers]
    have : (coordSqAlgHom R r I).toRingHom (coordProdOn R r I) = coordProdOn R r I ^ (1 + 1) :=
      coordSqAlgHom_coordProdOn R r I
    rw [this]
    exact isLocalization_powers_pow (S := Localization.Away (coordProdOn R r I))
      (coordProdOn R r I) 1
  exact CommRingCat.isPushout_of_isLocalization (coordSqAlgHom R r I).toRingHom
    (coordTorusSqOn R r I) (RingHom.ext fun a => (coordTorusSqOn_algebraMap R r I a))
    (Submonoid.powers (coordProdOn R r I))

/-- The square `U → U` over `π_I : 𝔸^r → 𝔸^r` is cartesian. -/
theorem coordKummerOn_isPullback :
    IsPullback (coordTorusSqHomOn R r I)
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I)))))
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I)))))
      (coordSquareOn R r I) := by
  classical
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (coordKummerOn_isPushout R r I).flip

/-- The open immersion `U = {∏_I x_i ≠ 0} ⟶ 𝔸^r`. -/
abbrev coordTorusJOn : Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))) ⟶
    Spec (CommRingCat.of (MvPolynomial (Fin r) R)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
    (Localization.Away (coordProdOn R r I))))

/-- **Finite base change** `j⁻¹ π_{I*} ≅ π_{t*} j⁻¹` for the cartesian square over `π_I`. -/
def coordBaseChangeOn :
    smallEtalePushforwardAb (coordSquareOn R r I) ⋙ smallEtalePullbackAb (coordTorusJOn R r I) ≅
      smallEtalePullbackAb (coordTorusJOn R r I) ⋙
        smallEtalePushforwardAb (coordTorusSqHomOn R r I) :=
  haveI : IsFinite (coordSquareOn R r I) := isFinite_coordSquareOn R r I
  haveI := isIso_smallEtaleBaseChangeAb_of_isFinite (coordTorusJOn R r I) (coordSquareOn R r I)
    (coordTorusSqHomOn R r I) (coordTorusJOn R r I) (coordKummerOn_isPullback R r I)
  asIso (smallEtaleBaseChangeAb (coordTorusJOn R r I) (coordSquareOn R r I)
    (coordTorusSqHomOn R r I) (coordTorusJOn R r I) (coordKummerOn_isPullback R r I).w)

/-- `π_{t*} const ⟶ j⁻¹ π_{I*} const`: inverse of base change, after `j⁻¹ const ≅ const`. -/
def coordBaseChangeInvOn :
    (smallEtalePushforwardAb (coordTorusSqHomOn R r I)).obj
        (constAb (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))) (zmodAb ℓ)) ⟶
      (smallEtalePullbackAb (coordTorusJOn R r I)).obj
        ((smallEtalePushforwardAb (coordSquareOn R r I)).obj
          (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R))) (zmodAb ℓ))) :=
  (smallEtalePushforwardAb (coordTorusSqHomOn R r I)).map
      (constPullbackIso (coordTorusJOn R r I) (smallEtaleAdjunctionAb (coordTorusJOn R r I))
        (zmodAb ℓ)).inv ≫
    ((coordBaseChangeOn R r I).app (constAb (Spec (CommRingCat.of (MvPolynomial (Fin r) R)))
      (zmodAb ℓ))).inv

/-- The canonical map `ρ_*ρ⁻¹Λ ⟶ j_I⁻¹ im e_I`, `I`-analogue of `coordKummerPre`: the difference of
`ρ_*(Λ_Y → q_*Λ_U)` and its twist by the deck involution `σ`, followed by
`ρ_* q_* Λ ≅ j⁻¹ π_{I*} Λ ⟶ j⁻¹ im e_I`. -/
def coordKummerPreOn (hℓ2 : ℓ ≠ 2) :
    (etaleModuleForgetAb (ZMod ℓ)
        (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).obj
        ((etaleModuleDirectImage (ZMod ℓ) (coordKummerCoverOn R r I)).obj
          ((etaleModuleInverseImage (ZMod ℓ) (coordKummerCoverOn R r I)).obj
            (coordKummerConstOn R r I ℓ))) ⟶
    (smallEtalePullbackAb
      (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
        (Localization.Away (coordProdOn R r I)))))).obj
      (Abelian.image (coordIdemOn R r I ℓ hℓ2)) :=
  (smallEtalePushforwardAb (coordKummerCoverOn R r I)).map
      (forgetInvImageIso ℓ (coordKummerCoverOn R r I)).hom ≫
    pushConstSub (coordKummerQOn R r I) (coordKummerQOn R r I ≫ coordKummerSigmaOn R r I)
        (coordKummerCoverOn R r I) (coordTorusSqHomOn R r I) (coordKummerQOn_comp_cover R r I)
        (coordTorusSqHomOn_eq_comp_sigma R r I) (zmodAb ℓ) ≫
    coordBaseChangeInvOn R r I ℓ ≫
    (smallEtalePullbackAb (coordTorusJOn R r I)).map (Abelian.factorThruImage (coordIdemOn R r I ℓ hℓ2))

theorem forget_unit_comp_coordKummerPreOn' :
    (etaleModuleForgetAb (ZMod ℓ)
      (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).map
      (coordKummerUnitOn R r I ℓ) ≫
      (smallEtalePushforwardAb (coordKummerCoverOn R r I)).map
        (forgetInvImageIso ℓ (coordKummerCoverOn R r I)).hom =
      (forgetConstIso ℓ _).hom ≫ deckTheta (coordKummerCoverOn R r I) (zmodAb ℓ) :=
  forget_unit_forgetInvImageIso ℓ (coordKummerCoverOn R r I)

/-- `e_I` kills the unit, so `coordKummerPreOn` kills `Λ`. -/
theorem forget_unit_comp_coordKummerPreOn (hℓ2 : ℓ ≠ 2) :
    (etaleModuleForgetAb (ZMod ℓ)
      (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).map
      (coordKummerUnitOn R r I ℓ) ≫ coordKummerPreOn R r I ℓ hℓ2 = 0 := by
  have h := forget_unit_forgetInvImageIso ℓ (coordKummerCoverOn R r I)
  have h2 := deckTheta_comp_pushConstSub (coordKummerQOn R r I)
    (coordKummerQOn R r I ≫ coordKummerSigmaOn R r I) (coordKummerCoverOn R r I)
    (coordTorusSqHomOn R r I) (coordKummerQOn_comp_cover R r I)
    (coordTorusSqHomOn_eq_comp_sigma R r I) (zmodAb ℓ)
  unfold coordKummerPreOn
  refine (Category.assoc _ _ _).symm.trans ?_
  erw [h]
  rw [Category.assoc, ← Category.assoc (deckTheta _ _), h2]
  simp

/-- The map `kummerSheafN → j_I⁻¹ im e_I`, descended from `coordKummerPreOn`. -/
def coordKummerMapOn (hℓ2 : ℓ ≠ 2) :
    (etaleModuleForgetAb (ZMod ℓ)
      (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).obj
          (ChowlaAndTwinPrimeOverFqT.kummerSheafN ℓ
            (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
              (coordProdOn R r I))) ⟶
        (smallEtalePullbackAb
          (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin r) R)
            (Localization.Away (coordProdOn R r I)))))).obj
          (Abelian.image (coordIdemOn R r I ℓ hℓ2)) :=
  haveI : (etaleModuleForgetAb (ZMod ℓ)
      (Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  (PreservesCokernel.iso _ (coordKummerUnitOn R r I ℓ)).hom ≫
    cokernel.desc _ (coordKummerPreOn R r I ℓ hℓ2) (forget_unit_comp_coordKummerPreOn R r I ℓ hℓ2)

end KummerMapOn

end ChowlaDraft.Pencil
