module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorus
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.DeckAction

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Sign changes of the torus and the `(ℤ/2)^r`-torsor of lifts along `z ↦ z²`

For the torus `𝔾_m^r = Spec (R[x₁,…,x_r][(∏ x_i)⁻¹])` we define the sign changes
`coordTorusSignVec v` (`z_i ↦ (-1)^{v i} z_i` for `v : Fin r → ZMod 2`) and the single sign changes
`coordTorusSign i`.  We prove that they commute with the squaring map `coordTorusSqHom`, with the open
immersion `coordTorusJ` into `𝔸^r` (and `signChange`), that `coordTorusSign i` intertwines
`coordKummerQ` with the deck involution `coordKummerSigma`, and that for an algebraically closed
field `Ω` and `2 ∈ Rˣ` the group `(Fin r → ZMod 2)` acts freely and transitively on the lifts of a
point `x : Spec Ω ⟶ 𝔾_m^r` through the squaring map (`coordTorusSqHom_lifts_bijective`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace ChowlaDraft.Pencil

section Ring

variable (R : Type u) [CommRing R] (r : ℕ)

/-- The `R`-algebra endomorphism `x_j ↦ (-1)^{v j} x_j` of `R[x₁,…,x_r]`. -/
def coordSignVecAlg (v : Fin r → ZMod 2) : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R :=
  MvPolynomial.aeval fun j => if v j = 0 then MvPolynomial.X j else -MvPolynomial.X j

lemma coordSignVecAlg_X (v : Fin r → ZMod 2) (j : Fin r) :
    coordSignVecAlg R r v (MvPolynomial.X j) =
      if v j = 0 then MvPolynomial.X j else -MvPolynomial.X j := by
  simp [coordSignVecAlg]

lemma coordSignVecAlg_coordProd (v : Fin r → ZMod 2) :
    coordSignVecAlg R r v (coordProd R r) =
      MvPolynomial.C (∏ j, (if v j = 0 then (1 : R) else -1)) * coordProd R r := by
  have h : ∀ j, (if v j = 0 then (MvPolynomial.X j : MvPolynomial (Fin r) R) else -MvPolynomial.X j) =
      MvPolynomial.C (if v j = 0 then (1 : R) else -1) * MvPolynomial.X j := by
    intro j; split_ifs <;> simp
  simp only [coordProd, map_prod, coordSignVecAlg_X]
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, ← map_prod MvPolynomial.C]

lemma isUnit_signProd (v : Fin r → ZMod 2) : IsUnit (∏ j, (if v j = 0 then (1 : R) else -1)) :=
  Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    (fun j _ => by split_ifs <;> simp)

lemma isUnit_algebraMap_X (j : Fin r) :
    IsUnit (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)) :=
  isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun i => (MvPolynomial.X i : MvPolynomial (Fin r) R))
    (Finset.mem_univ j))) (isUnit_coordProd R r)

/-- Ring homomorphisms out of the torus are determined by their values on `R` and the `x_j`. -/
lemma coordTorus_ringHom_ext {S : Type*} [Semiring S] {f g : coordTorus R r →+* S}
    (hC : ∀ c : R, f (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.C c)) = g (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.C c)))
    (hX : ∀ j, f (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)) = g (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j))) :
    f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (coordProd R r))
    (MvPolynomial.ringHom_ext (f := f.comp (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)))
      (g := g.comp (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))) (fun c => hC c) (fun j => hX j))

/-- The sign change `z_j ↦ (-1)^{v j} z_j` of the torus, as a ring map. -/
def coordTorusSignRing (v : Fin r → ZMod 2) : coordTorus R r →+* coordTorus R r :=
  IsLocalization.Away.lift (coordProd R r)
    (g := (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)).comp
      (coordSignVecAlg R r v).toRingHom)
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordSignVecAlg R r v (coordProd R r)))
      rw [coordSignVecAlg_coordProd, map_mul]
      exact ((isUnit_signProd R r v).map _ |>.map _).mul (isUnit_coordProd R r))

lemma coordTorusSignRing_algebraMap (v : Fin r → ZMod 2) (a : MvPolynomial (Fin r) R) :
    coordTorusSignRing R r v (algebraMap _ _ a) =
      algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (coordSignVecAlg R r v a) :=
  IsLocalization.lift_eq _ _

lemma coordTorusSignRing_X (v : Fin r → ZMod 2) (j : Fin r) :
    coordTorusSignRing R r v (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)) =
      if v j = 0 then algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)
        else -algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j) := by
  rw [coordTorusSignRing_algebraMap, coordSignVecAlg_X]
  split_ifs <;> simp

lemma coordTorusSignRing_C (v : Fin r → ZMod 2) (c : R) :
    coordTorusSignRing R r v (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.C c)) =
      algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.C c) := by
  rw [coordTorusSignRing_algebraMap]
  simp [coordSignVecAlg]

lemma coordTorusSignRing_comp_sq (v : Fin r → ZMod 2) :
    (coordTorusSignRing R r v).comp (coordTorusSq R r) = coordTorusSq R r := by
  refine coordTorus_ringHom_ext R r (fun c => ?_) (fun j => ?_)
  · simp [coordTorusSq_algebraMap, coordTorusSignRing_algebraMap, coordSignVecAlg]
  · simp only [RingHom.comp_apply, coordTorusSq_algebraMap, coordTorusSignRing_algebraMap]
    by_cases h : v j = 0 <;> simp [coordSignVecAlg, h]

lemma zmod_two_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

lemma coordTorusSignRing_comp (v w : Fin r → ZMod 2) :
    (coordTorusSignRing R r v).comp (coordTorusSignRing R r w) = coordTorusSignRing R r (v + w) := by
  refine coordTorus_ringHom_ext R r (fun c => ?_) (fun j => ?_)
  · simp [coordTorusSignRing_C]
  · simp only [RingHom.comp_apply, coordTorusSignRing_X, Pi.add_apply]
    by_cases ha : v j = 0 <;> by_cases hb : w j = 0
    · simp [ha, hb, coordTorusSignRing_X]
    · simp [ha, hb, coordTorusSignRing_X]
    · simp [ha, hb, coordTorusSignRing_X]
    · have ha' := zmod_two_eq_one ha
      have hb' := zmod_two_eq_one hb
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [ha, hb, ha', hb', h11, coordTorusSignRing_X]

lemma coordTorusSignRing_zero : coordTorusSignRing R r 0 = RingHom.id _ := by
  refine coordTorus_ringHom_ext R r (fun c => ?_) (fun j => ?_)
  · simp [coordTorusSignRing_C]
  · simp [coordTorusSignRing_X]

end Ring

section Spec

variable (R : Type u) [CommRing R] (r : ℕ)

/-- The sign change `z_j ↦ (-1)^{v j} z_j` of the torus `𝔾_m^r`. -/
def coordTorusSignVec (v : Fin r → ZMod 2) :
    Spec (CommRingCat.of (coordTorus R r)) ⟶ Spec (CommRingCat.of (coordTorus R r)) :=
  Spec.map (CommRingCat.ofHom (coordTorusSignRing R r v))

/-- The sign change `σ_i : z_i ↦ -z_i` of the torus `𝔾_m^r`. -/
def coordTorusSign (i : Fin r) :
    Spec (CommRingCat.of (coordTorus R r)) ⟶ Spec (CommRingCat.of (coordTorus R r)) :=
  coordTorusSignVec R r (Pi.single i 1)

lemma spec_map_comp_ofHom {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp]; rfl

lemma spec_map_ofHom_inj {A B : Type u} [CommRing A] [CommRing B] {f g : A →+* B} :
    Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom g) ↔ f = g :=
  ⟨fun h => congrArg (fun k => k.hom) (Spec.map_injective h), fun h => by rw [h]⟩

lemma coordTorusSignVec_comp (v w : Fin r → ZMod 2) :
    coordTorusSignVec R r v ≫ coordTorusSignVec R r w = coordTorusSignVec R r (v + w) := by
  unfold coordTorusSignVec
  rw [spec_map_comp_ofHom, coordTorusSignRing_comp]

lemma coordTorusSignVec_zero : coordTorusSignVec R r 0 = 𝟙 _ := by
  unfold coordTorusSignVec
  rw [coordTorusSignRing_zero, ← Spec.map_id]; rfl

lemma coordTorusSignVec_comp_sqHom (v : Fin r → ZMod 2) :
    coordTorusSignVec R r v ≫ coordTorusSqHom R r = coordTorusSqHom R r := by
  unfold coordTorusSignVec
  rw [spec_map_comp_ofHom, coordTorusSignRing_comp_sq]

lemma coordTorusSignVec_comm (v w : Fin r → ZMod 2) :
    coordTorusSignVec R r v ≫ coordTorusSignVec R r w =
      coordTorusSignVec R r w ≫ coordTorusSignVec R r v := by
  rw [coordTorusSignVec_comp, coordTorusSignVec_comp, add_comm]

lemma coordTorusSignVec_comp_self (v : Fin r → ZMod 2) :
    coordTorusSignVec R r v ≫ coordTorusSignVec R r v = 𝟙 _ := by
  rw [coordTorusSignVec_comp, ← coordTorusSignVec_zero]
  congr 1
  ext j; simp [CharTwo.add_self_eq_zero]

/-- `σ_i ≫ π = π` for the squaring map of the torus. -/
theorem coordTorusSign_comp_sqHom (i : Fin r) :
    coordTorusSign R r i ≫ coordTorusSqHom R r = coordTorusSqHom R r :=
  coordTorusSignVec_comp_sqHom R r _

/-- `σ_i` is an involution. -/
theorem coordTorusSign_comp_self (i : Fin r) :
    coordTorusSign R r i ≫ coordTorusSign R r i = 𝟙 _ :=
  coordTorusSignVec_comp_self R r _

/-- The sign changes commute. -/
theorem coordTorusSign_comm (i j : Fin r) :
    coordTorusSign R r i ≫ coordTorusSign R r j = coordTorusSign R r j ≫ coordTorusSign R r i :=
  coordTorusSignVec_comm R r _ _

lemma coordSignVecAlg_single (i : Fin r) :
    coordSignVecAlg R r (Pi.single i 1) = signAlgHom R r i := by
  refine MvPolynomial.algHom_ext fun j => ?_
  rw [coordSignVecAlg_X, signAlgHom_apply]
  by_cases h : j = i <;> simp [h]

/-- `coordTorusSign i` is induced by the algebra map `signAlgHom i` of `𝔸^r`. -/
lemma coordTorusSign_algebraMap (i : Fin r) (a : MvPolynomial (Fin r) R) :
    (coordTorusSignRing R r (Pi.single i 1)) (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) a) =
      algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (signAlgHom R r i a) := by
  rw [coordTorusSignRing_algebraMap, coordSignVecAlg_single]

/-- Compatibility of `σ_i` with the sign change of `𝔸^r` (DeckAction). -/
theorem coordTorusSign_comp_J (i : Fin r) :
    coordTorusSign R r i ≫ coordTorusJ R r = coordTorusJ R r ≫ signChange R r i := by
  unfold coordTorusSign coordTorusSignVec coordTorusJ signChange
  rw [spec_map_comp_ofHom, spec_map_comp_ofHom]
  congr 2
  exact RingHom.ext fun a => coordTorusSign_algebraMap R r i a

lemma coordTorusSignRing_coordKummerG (i : Fin r) :
    coordTorusSignRing R r (Pi.single i 1) (coordKummerG R r) = -coordKummerG R r := by
  rw [coordKummerG, coordTorusSignRing_algebraMap, coordSignVecAlg_coordProd, map_mul]
  have : (∏ j : Fin r, (if (Pi.single i (1 : ZMod 2) : Fin r → ZMod 2) j = 0 then (1 : R) else -1)) = -1 := by
    have h : ∀ j : Fin r, (if (Pi.single i (1 : ZMod 2) : Fin r → ZMod 2) j = 0 then (1 : R) else -1) =
        if j = i then -1 else 1 := by
      intro j; by_cases h : j = i <;> simp [h]
    rw [Finset.prod_congr rfl (fun j _ => h j)]
    simp
  rw [this]; simp

/-- `q(…, -z_i, …) = σ(q(z))`: the sign change `σ_i` of the torus lifts the deck involution. -/
theorem coordTorusSign_comp_coordKummerQ (i : Fin r) :
    coordTorusSign R r i ≫ coordKummerQ R r = coordKummerQ R r ≫ coordKummerSigma R r := by
  unfold coordTorusSign coordTorusSignVec coordKummerQ coordKummerSigma
  rw [spec_map_comp_ofHom, spec_map_comp_ofHom]
  congr 2
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes, coordKummerLift_algebraMap]
    rw [← RingHom.comp_apply, coordTorusSignRing_comp_sq]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hr : coordKummerLift R r (AdjoinRoot.root _) = coordKummerG R r := AdjoinRoot.lift_root _
    rw [ChowlaDraft.QuadraticCover.signAut_root, hr]
    have h1 : ChowlaDraft.QuadraticCover.signRoot (G := coordKummerG R r) 1 =
        -AdjoinRoot.root _ := by
      simp [ChowlaDraft.QuadraticCover.signRoot]
    rw [h1, map_neg, hr, coordTorusSignRing_coordKummerG]

end Spec

section Lifts

variable (R : Type u) [CommRing R] (r : ℕ) {Ω : Type u} [Field Ω]

/-- Every point of the torus with values in a field is the spectrum of a ring map. -/
lemma exists_ringHom_of_hom (y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r))) :
    ∃ φ : coordTorus R r →+* Ω, y = Spec.map (CommRingCat.ofHom φ) := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective y
  exact ⟨ψ.hom, rfl⟩

/-- Two lifts of a point through the squaring map differ by a sign vector (ring-level). -/
lemma exists_signVec_of_comp_sq_eq (φ φ0 : coordTorus R r →+* Ω)
    (h : φ.comp (coordTorusSq R r) = φ0.comp (coordTorusSq R r)) :
    ∃ v : Fin r → ZMod 2, φ = φ0.comp (coordTorusSignRing R r v) := by
  classical
  have hsq : ∀ a, φ (coordTorusSq R r a) = φ0 (coordTorusSq R r a) := fun a => RingHom.congr_fun h a
  have hX : ∀ j, φ (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)) =
        φ0 (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)) ∨
      φ (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)) =
        -φ0 (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)) := by
    intro j
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    have := hsq (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j))
    rw [coordTorusSq_algebraMap] at this
    simpa [pow_two] using this
  refine ⟨fun j => if φ (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)) =
      φ0 (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)) then 0 else 1, ?_⟩
  refine coordTorus_ringHom_ext R r (fun c => ?_) (fun j => ?_)
  · have := hsq (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.C c))
    rw [coordTorusSq_algebraMap] at this
    simpa [coordTorusSignRing_C] using this
  · rw [RingHom.comp_apply, coordTorusSignRing_X]
    by_cases hj : φ (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j)) =
        φ0 (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j))
    · simp [hj]
    · rw [if_neg hj]
      simp only [one_ne_zero, if_false, map_neg]
      exact (hX j).resolve_left hj

/-- A point of the torus with values in a field has nonzero coordinates. -/
lemma isUnit_apply_X (φ : coordTorus R r →+* Ω) (j : Fin r) :
    IsUnit (φ (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j))) :=
  (isUnit_algebraMap_X R r j).map φ

/-- **Existence of lifts** along `z ↦ z²` over an algebraically closed field. -/
theorem exists_lift_coordTorusSqHom [IsAlgClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r))) :
    ∃ y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r)),
      y ≫ coordTorusSqHom R r = x := by
  obtain ⟨ψ, rfl⟩ := exists_ringHom_of_hom R r x
  choose w hw using fun j : Fin r =>
    IsAlgClosed.exists_pow_nat_eq
      (ψ (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) (MvPolynomial.X j))) two_pos
  let φA : MvPolynomial (Fin r) R →+* Ω :=
    MvPolynomial.eval₂Hom (ψ.comp ((algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)).comp
      MvPolynomial.C)) w
  have hprod : φA (coordProd R r) = ∏ j, w j := by simp [φA, coordProd]
  have hunit : IsUnit (φA (coordProd R r)) := by
    rw [hprod]
    refine (isUnit_pow_iff (two_ne_zero)).1 ?_
    rw [← Finset.prod_pow, Finset.prod_congr rfl (fun j _ => hw j), ← map_prod]
    simpa [coordProd, map_prod] using (isUnit_coordProd R r).map ψ
  let φ : coordTorus R r →+* Ω := IsLocalization.Away.lift (coordProd R r) hunit
  have hφ : ∀ a, φ (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r) a) = φA a :=
    fun a => IsLocalization.lift_eq _ _
  refine ⟨Spec.map (CommRingCat.ofHom φ), ?_⟩
  unfold coordTorusSqHom
  rw [spec_map_comp_ofHom, spec_map_ofHom_inj]
  refine coordTorus_ringHom_ext R r (fun c => ?_) (fun j => ?_)
  · simp [coordTorusSq_algebraMap, hφ, φA]
  · simp only [RingHom.comp_apply, coordTorusSq_algebraMap, hφ]
    simp [φA, ← hw j, pow_two]

variable {R r}

/-- **Free and transitive action on lifts.**  Let `Ω` be an algebraically closed field, `2` a unit
in `R`, `x : Spec Ω ⟶ 𝔾_m^r` and `y0` a lift of `x` through the squaring map `z ↦ z²`.  Then
`v ↦ y0 ≫ σ^v` is a bijection from `(ℤ/2)^r` onto the set of all lifts of `x`. -/
theorem coordTorusSqHom_lifts_bijective [IsAlgClosed Ω] (h2 : IsUnit (2 : R))
    (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r)))
    (y0 : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r)))
    (hy0 : y0 ≫ coordTorusSqHom R r = x) :
    Function.Bijective (fun v : Fin r → ZMod 2 =>
      (⟨y0 ≫ coordTorusSignVec R r v, by
        rw [Category.assoc, coordTorusSignVec_comp_sqHom, hy0]⟩ :
        {y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r)) //
          y ≫ coordTorusSqHom R r = x})) := by
  obtain ⟨φ0, rfl⟩ := exists_ringHom_of_hom R r y0
  constructor
  · intro v w hvw
    have h := congrArg Subtype.val hvw
    simp only [coordTorusSignVec, spec_map_comp_ofHom, spec_map_ofHom_inj] at h
    have h2Ω : (2 : Ω) ≠ 0 := by
      let f : R →+* Ω := (φ0.comp (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r))).comp
        (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)
      have h3 : IsUnit (f 2) := h2.map f
      rw [map_ofNat] at h3
      exact h3.ne_zero
    funext j
    have e := RingHom.congr_fun h (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)
      (MvPolynomial.X j))
    have hne := (isUnit_apply_X R r φ0 j).ne_zero
    simp only [RingHom.comp_apply, coordTorusSignRing_X] at e
    by_cases hv : v j = 0 <;> by_cases hw : w j = 0
    · rw [hv, hw]
    · simp only [hv, hw, if_true, if_false, map_neg] at e
      exact absurd (by
        have : (2 : Ω) * φ0 (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)
          (MvPolynomial.X j)) = 0 := by linear_combination e
        exact (mul_eq_zero.1 this).resolve_left h2Ω) hne
    · simp only [hv, hw, if_true, if_false, map_neg] at e
      exact absurd (by
        have : (2 : Ω) * φ0 (algebraMap (MvPolynomial (Fin r) R) (coordTorus R r)
          (MvPolynomial.X j)) = 0 := by linear_combination -e
        exact (mul_eq_zero.1 this).resolve_left h2Ω) hne
    · rw [zmod_two_eq_one hv, zmod_two_eq_one hw]
  · rintro ⟨y, hy⟩
    obtain ⟨φ, rfl⟩ := exists_ringHom_of_hom R r y
    have h : φ.comp (coordTorusSq R r) = φ0.comp (coordTorusSq R r) := by
      rw [← hy0] at hy
      unfold coordTorusSqHom at hy
      rwa [spec_map_comp_ofHom, spec_map_comp_ofHom, spec_map_ofHom_inj] at hy
    obtain ⟨v, hv⟩ := exists_signVec_of_comp_sq_eq R r φ φ0 h
    refine ⟨v, Subtype.ext ?_⟩
    simp only [coordTorusSignVec, spec_map_comp_ofHom, hv]

/-- Any two lifts of `x` differ by a unique sign vector. -/
theorem existsUnique_signVec_of_lifts [IsAlgClosed Ω] (h2 : IsUnit (2 : R))
    (x y0 y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (coordTorus R r)))
    (hy0 : y0 ≫ coordTorusSqHom R r = x) (hy : y ≫ coordTorusSqHom R r = x) :
    ∃! v : Fin r → ZMod 2, y0 ≫ coordTorusSignVec R r v = y := by
  obtain ⟨v, hv⟩ := (coordTorusSqHom_lifts_bijective h2 x y0 hy0).2 ⟨y, hy⟩
  refine ⟨v, congrArg Subtype.val hv, fun w hw => ?_⟩
  exact (coordTorusSqHom_lifts_bijective h2 x y0 hy0).1 (Subtype.ext (hw.trans (congrArg Subtype.val hv).symm))

end Lifts

end ChowlaDraft.Pencil
