module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordSquareOnKummer
public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorusLifts

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Sign changes of the `I`-torus

The `I`-analogue of the first half of `CoordTorusLifts.lean`.  For the `I`-torus
`U = Spec (R[x₁,…,x_r][(∏_{i∈I} x_i)⁻¹])` we define the sign changes `coordTorusSignVecOn v`
(`z_j ↦ (-1)^{v j} z_j`, for `v : Fin r → ZMod 2`) and `coordTorusSignOn i`.  The ring map exists for
every `v` (it sends `∏_I x_i` to `± ∏_I x_i`); the compatibility statements with the squaring map
`coordTorusSqHomOn` of the `I`-coordinates need `v` to be supported in `I`, and those with
`coordKummerQOn` need `i ∈ I`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace ChowlaDraft.Pencil

section Ring

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r))

lemma coordSignVecAlg_coordProdOn (v : Fin r → ZMod 2) :
    coordSignVecAlg R r v (coordProdOn R r I) =
      MvPolynomial.C (∏ j ∈ I, (if v j = 0 then (1 : R) else -1)) * coordProdOn R r I := by
  have h : ∀ j, (if v j = 0 then (MvPolynomial.X j : MvPolynomial (Fin r) R) else -MvPolynomial.X j) =
      MvPolynomial.C (if v j = 0 then (1 : R) else -1) * MvPolynomial.X j := by
    intro j; split_ifs <;> simp
  simp only [coordProdOn, map_prod, coordSignVecAlg_X]
  rw [Finset.prod_congr rfl (fun j _ => h j), Finset.prod_mul_distrib, ← map_prod MvPolynomial.C]

lemma isUnit_signProdOn (v : Fin r → ZMod 2) : IsUnit (∏ j ∈ I, (if v j = 0 then (1 : R) else -1)) :=
  Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    (fun j _ => by split_ifs <;> simp)

/-- Ring homomorphisms out of the `I`-torus are determined by their values on `R` and the `x_j`. -/
lemma coordTorusOn_ringHom_ext {S : Type*} [Semiring S]
    {f g : Localization.Away (coordProdOn R r I) →+* S}
    (hC : ∀ c : R, f (algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.C c)) =
      g (algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.C c)))
    (hX : ∀ j, f (algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.X j)) =
      g (algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.X j))) :
    f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (coordProdOn R r I))
    (MvPolynomial.ringHom_ext
      (f := f.comp (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))))
      (g := g.comp (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))))
      (fun c => hC c) (fun j => hX j))

/-- The sign change `z_j ↦ (-1)^{v j} z_j` of the `I`-torus, as a ring map. -/
def coordTorusSignRingOn (v : Fin r → ZMod 2) :
    Localization.Away (coordProdOn R r I) →+* Localization.Away (coordProdOn R r I) :=
  IsLocalization.Away.lift (coordProdOn R r I)
    (g := (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))).comp
      (coordSignVecAlg R r v).toRingHom)
    (by
      change IsUnit (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
        (coordSignVecAlg R r v (coordProdOn R r I)))
      rw [coordSignVecAlg_coordProdOn, map_mul]
      exact ((isUnit_signProdOn R r I v).map _ |>.map _).mul
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (coordProdOn R r I))
          (coordProdOn R r I)))

lemma coordTorusSignRingOn_algebraMap (v : Fin r → ZMod 2) (a : MvPolynomial (Fin r) R) :
    coordTorusSignRingOn R r I v (algebraMap _ _ a) =
      algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
        (coordSignVecAlg R r v a) :=
  IsLocalization.lift_eq _ _

lemma coordTorusSignRingOn_X (v : Fin r → ZMod 2) (j : Fin r) :
    coordTorusSignRingOn R r I v
        (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
          (MvPolynomial.X j)) =
      if v j = 0 then algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.X j)
        else -algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.X j) := by
  rw [coordTorusSignRingOn_algebraMap, coordSignVecAlg_X]
  split_ifs <;> simp

lemma coordTorusSignRingOn_C (v : Fin r → ZMod 2) (c : R) :
    coordTorusSignRingOn R r I v
        (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
          (MvPolynomial.C c)) =
      algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.C c) := by
  rw [coordTorusSignRingOn_algebraMap]
  simp [coordSignVecAlg]

/-- Sign changes supported in `I` commute with the squaring map of the `I`-coordinates. -/
lemma coordTorusSignRingOn_comp_sq {v : Fin r → ZMod 2} (hv : ∀ j ∉ I, v j = 0) :
    (coordTorusSignRingOn R r I v).comp (coordTorusSqOn R r I) = coordTorusSqOn R r I := by
  classical
  refine coordTorusOn_ringHom_ext R r I (fun c => ?_) (fun j => ?_)
  · simp [coordTorusSqOn_algebraMap, coordTorusSignRingOn_algebraMap, coordSignVecAlg]
  · simp only [RingHom.comp_apply, coordTorusSqOn_algebraMap, coordTorusSignRingOn_algebraMap]
    by_cases hj : j ∈ I
    · by_cases h : v j = 0 <;> simp [coordSignVecAlg, h, hj]
    · simp [coordSignVecAlg, hj, hv j hj]

lemma coordTorusSignRingOn_comp (v w : Fin r → ZMod 2) :
    (coordTorusSignRingOn R r I v).comp (coordTorusSignRingOn R r I w) =
      coordTorusSignRingOn R r I (v + w) := by
  refine coordTorusOn_ringHom_ext R r I (fun c => ?_) (fun j => ?_)
  · simp [coordTorusSignRingOn_C]
  · simp only [RingHom.comp_apply, coordTorusSignRingOn_X, Pi.add_apply]
    by_cases ha : v j = 0 <;> by_cases hb : w j = 0
    · simp [ha, hb, coordTorusSignRingOn_X]
    · simp [ha, hb, coordTorusSignRingOn_X]
    · simp [ha, hb, coordTorusSignRingOn_X]
    · have ha' := zmod_two_eq_one ha
      have hb' := zmod_two_eq_one hb
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp [ha, hb, ha', hb', h11, coordTorusSignRingOn_X]

lemma coordTorusSignRingOn_zero : coordTorusSignRingOn R r I 0 = RingHom.id _ := by
  refine coordTorusOn_ringHom_ext R r I (fun c => ?_) (fun j => ?_)
  · simp [coordTorusSignRingOn_C]
  · simp [coordTorusSignRingOn_X]

end Ring

section Spec

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r))

/-- The sign change `z_j ↦ (-1)^{v j} z_j` of the `I`-torus. -/
def coordTorusSignVecOn (v : Fin r → ZMod 2) :
    Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))) ⟶
      Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))) :=
  Spec.map (CommRingCat.ofHom (coordTorusSignRingOn R r I v))

/-- The sign change `σ_i : z_i ↦ -z_i` of the `I`-torus. -/
def coordTorusSignOn (i : Fin r) :
    Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))) ⟶
      Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))) :=
  coordTorusSignVecOn R r I (Pi.single i 1)

lemma coordTorusSignVecOn_comp (v w : Fin r → ZMod 2) :
    coordTorusSignVecOn R r I v ≫ coordTorusSignVecOn R r I w =
      coordTorusSignVecOn R r I (v + w) := by
  unfold coordTorusSignVecOn
  rw [spec_map_comp_ofHom, coordTorusSignRingOn_comp]

lemma coordTorusSignVecOn_zero : coordTorusSignVecOn R r I 0 = 𝟙 _ := by
  unfold coordTorusSignVecOn
  rw [coordTorusSignRingOn_zero, ← Spec.map_id]; rfl

lemma coordTorusSignVecOn_comp_sqHom {v : Fin r → ZMod 2} (hv : ∀ j ∉ I, v j = 0) :
    coordTorusSignVecOn R r I v ≫ coordTorusSqHomOn R r I = coordTorusSqHomOn R r I := by
  unfold coordTorusSignVecOn
  rw [spec_map_comp_ofHom, coordTorusSignRingOn_comp_sq R r I hv]

lemma coordTorusSignVecOn_comm (v w : Fin r → ZMod 2) :
    coordTorusSignVecOn R r I v ≫ coordTorusSignVecOn R r I w =
      coordTorusSignVecOn R r I w ≫ coordTorusSignVecOn R r I v := by
  rw [coordTorusSignVecOn_comp, coordTorusSignVecOn_comp, add_comm]

lemma coordTorusSignVecOn_comp_self (v : Fin r → ZMod 2) :
    coordTorusSignVecOn R r I v ≫ coordTorusSignVecOn R r I v = 𝟙 _ := by
  rw [coordTorusSignVecOn_comp, ← coordTorusSignVecOn_zero R r I]
  congr 1
  ext j; simp [CharTwo.add_self_eq_zero]

/-- `σ_i ≫ π_t = π_t` for `i ∈ I`. -/
theorem coordTorusSignOn_comp_sqHom {i : Fin r} (hi : i ∈ I) :
    coordTorusSignOn R r I i ≫ coordTorusSqHomOn R r I = coordTorusSqHomOn R r I :=
  coordTorusSignVecOn_comp_sqHom R r I (fun j hj => by
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [Pi.single_apply, this])

/-- `σ_i` is an involution. -/
theorem coordTorusSignOn_comp_self (i : Fin r) :
    coordTorusSignOn R r I i ≫ coordTorusSignOn R r I i = 𝟙 _ :=
  coordTorusSignVecOn_comp_self R r I _

/-- The sign changes commute. -/
theorem coordTorusSignOn_comm (i j : Fin r) :
    coordTorusSignOn R r I i ≫ coordTorusSignOn R r I j =
      coordTorusSignOn R r I j ≫ coordTorusSignOn R r I i :=
  coordTorusSignVecOn_comm R r I _ _

/-- Compatibility of `σ_i` with the sign change of `𝔸^r` (DeckAction). -/
theorem coordTorusSignOn_comp_JOn (i : Fin r) :
    coordTorusSignOn R r I i ≫ coordTorusJOn R r I = coordTorusJOn R r I ≫ signChange R r i := by
  unfold coordTorusSignOn coordTorusSignVecOn signChange
  rw [spec_map_comp_ofHom, spec_map_comp_ofHom]
  congr 2
  exact RingHom.ext fun a => by
    rw [RingHom.comp_apply, coordTorusSignRingOn_algebraMap, coordSignVecAlg_single]
    rfl

lemma coordTorusSignRingOn_coordKummerGOn {i : Fin r} (hi : i ∈ I) :
    coordTorusSignRingOn R r I (Pi.single i 1) (coordKummerGOn R r I) = -coordKummerGOn R r I := by
  rw [coordKummerGOn, coordTorusSignRingOn_algebraMap, coordSignVecAlg_coordProdOn, map_mul]
  have : (∏ j ∈ I, (if (Pi.single i (1 : ZMod 2) : Fin r → ZMod 2) j = 0 then (1 : R) else -1)) =
      -1 := by
    have h : ∀ j : Fin r, (if (Pi.single i (1 : ZMod 2) : Fin r → ZMod 2) j = 0 then (1 : R) else -1) =
        if j = i then -1 else 1 := by
      intro j; by_cases h : j = i <;> simp [h]
    rw [Finset.prod_congr rfl (fun j _ => h j)]
    simp [hi]
  rw [this]; simp

/-- `q_I(…, -z_i, …) = σ(q_I(z))` for `i ∈ I`: the sign change lifts the deck involution. -/
theorem coordTorusSignOn_comp_coordKummerQOn {i : Fin r} (hi : i ∈ I) :
    coordTorusSignOn R r I i ≫ coordKummerQOn R r I =
      coordKummerQOn R r I ≫ coordKummerSigmaOn R r I := by
  unfold coordTorusSignOn coordTorusSignVecOn coordKummerQOn coordKummerSigmaOn
  rw [spec_map_comp_ofHom, spec_map_comp_ofHom]
  congr 2
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes, coordKummerLiftOn_algebraMap]
    rw [← RingHom.comp_apply, coordTorusSignRingOn_comp_sq R r I]
    intro j hj
    have : j ≠ i := fun h => hj (h ▸ hi)
    simp [Pi.single_apply, this]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hr : coordKummerLiftOn R r I (AdjoinRoot.root _) = coordKummerGOn R r I :=
      AdjoinRoot.lift_root _
    rw [ChowlaDraft.QuadraticCover.signAut_root, hr]
    have h1 : ChowlaDraft.QuadraticCover.signRoot (G := coordKummerGOn R r I) 1 =
        -AdjoinRoot.root _ := by
      simp [ChowlaDraft.QuadraticCover.signRoot]
    rw [h1, map_neg, hr, coordTorusSignRingOn_coordKummerGOn R r I hi]

end Spec

end ChowlaDraft.Pencil
