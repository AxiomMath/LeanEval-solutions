module

public import LeanEval.Chowla.ChowlaDraft.Etale.Pencil.CoordTorusSignOn

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The `(ℤ/2)^I`-torsor of lifts along the squaring map of the `I`-torus

The `I`-analogue of the second half of `CoordTorusLifts.lean`.  Let
`U = Spec (R[x₁,…,x_r][(∏_{i∈I} x_i)⁻¹])` and `π_I = coordTorusSqHomOn : U ⟶ U`,
`z ↦ (z_i²)_{i∈I}, (z_j)_{j∉I}`.  For `Ω` an algebraically closed field and `2 ∈ Rˣ` we show
that every `x : Spec Ω ⟶ U` has a lift along `π_I` (`exists_lift_coordTorusSqHomOn`), and that
the sign vectors supported in `I` act freely and transitively on the set of lifts
(`coordTorusSqHomOn_lifts_bijective`, `existsUnique_signVec_of_liftsOn`,
`coordTorusSqHomOn_lifts_gen`).

Adapted from `CoordTorusLifts.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace ChowlaDraft.Pencil

section Lifts

variable (R : Type u) [CommRing R] (r : ℕ) (I : Finset (Fin r)) {Ω : Type u} [Field Ω]

/-- Every point of the `I`-torus with values in a field is the spectrum of a ring map. -/
lemma exists_ringHom_of_homOn
    (y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))) :
    ∃ φ : Localization.Away (coordProdOn R r I) →+* Ω, y = Spec.map (CommRingCat.ofHom φ) := by
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective y
  exact ⟨ψ.hom, rfl⟩

lemma isUnit_algebraMap_XOn {j : Fin r} (hj : j ∈ I) :
    IsUnit (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
      (MvPolynomial.X j)) :=
  isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem
    (fun i => (MvPolynomial.X i : MvPolynomial (Fin r) R)) hj))
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (coordProdOn R r I))
      (coordProdOn R r I))

/-- Two lifts of a point through the squaring map of the `I`-torus differ by a sign vector
supported in `I` (ring-level). -/
lemma exists_signVec_of_comp_sqOn (φ φ0 : Localization.Away (coordProdOn R r I) →+* Ω)
    (h : φ.comp (coordTorusSqOn R r I) = φ0.comp (coordTorusSqOn R r I)) :
    ∃ v : Fin r → ZMod 2, (∀ j ∉ I, v j = 0) ∧ φ = φ0.comp (coordTorusSignRingOn R r I v) := by
  classical
  set e : Fin r → Localization.Away (coordProdOn R r I) :=
    fun j => algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.X j) with he
  have hsq : ∀ a, φ (coordTorusSqOn R r I a) = φ0 (coordTorusSqOn R r I a) :=
    fun a => RingHom.congr_fun h a
  have hX : ∀ j, j ∈ I → φ (e j) = φ0 (e j) ∨ φ (e j) = -φ0 (e j) := by
    intro j hj
    refine sq_eq_sq_iff_eq_or_eq_neg.1 ?_
    have := hsq (e j)
    rw [he, coordTorusSqOn_algebraMap] at this
    simpa [coordSqAlgHom, hj, pow_two] using this
  have hX' : ∀ j, j ∉ I → φ (e j) = φ0 (e j) := by
    intro j hj
    have := hsq (e j)
    rw [he, coordTorusSqOn_algebraMap] at this
    simpa [coordSqAlgHom, hj] using this
  refine ⟨fun j => if φ (e j) = φ0 (e j) then 0 else 1, fun j hj => by simp [hX' j hj], ?_⟩
  refine coordTorusOn_ringHom_ext R r I (fun c => ?_) (fun j => ?_)
  · have := hsq (algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.C c))
    rw [coordTorusSqOn_algebraMap] at this
    simpa [coordTorusSignRingOn_C, coordSqAlgHom] using this
  · rw [RingHom.comp_apply, coordTorusSignRingOn_X]
    by_cases hj : φ (e j) = φ0 (e j)
    · simp [hj]; exact hj
    · have hjI : j ∈ I := by
        by_contra hjI; exact hj (hX' j hjI)
      rw [if_neg (by simpa [← he] using hj)]
      simp only [map_neg]
      exact (hX j hjI).resolve_left hj

/-- **Existence of lifts** along the squaring map of the `I`-torus over an algebraically closed
field. -/
theorem exists_lift_coordTorusSqHomOn [IsAlgClosed Ω]
    (x : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))) :
    ∃ y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))),
      y ≫ coordTorusSqHomOn R r I = x := by
  classical
  obtain ⟨ψ, rfl⟩ := exists_ringHom_of_homOn R r I x
  have hw : ∀ j : Fin r, ∃ w : Ω, w ^ 2 = ψ (algebraMap (MvPolynomial (Fin r) R) _
      (MvPolynomial.X j)) := fun j => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose w0 hw0 using hw
  let w : Fin r → Ω := fun j => if j ∈ I then w0 j else
    ψ (algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.X j))
  let φA : MvPolynomial (Fin r) R →+* Ω :=
    MvPolynomial.eval₂Hom (ψ.comp ((algebraMap (MvPolynomial (Fin r) R)
      (Localization.Away (coordProdOn R r I))).comp MvPolynomial.C)) w
  have hprod : φA (coordProdOn R r I) = ∏ j ∈ I, w j := by simp [φA, coordProdOn]
  have hunit : IsUnit (φA (coordProdOn R r I)) := by
    rw [hprod]
    refine (isUnit_pow_iff two_ne_zero).1 ?_
    rw [← Finset.prod_pow, Finset.prod_congr rfl (fun j hj => by simp only [w, if_pos hj]; exact hw0 j),
      ← map_prod]
    have := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (coordProdOn R r I))
      (coordProdOn R r I)).map ψ
    simpa [coordProdOn, map_prod] using this
  let φ : Localization.Away (coordProdOn R r I) →+* Ω :=
    IsLocalization.Away.lift (coordProdOn R r I) hunit
  have hφ : ∀ a, φ (algebraMap (MvPolynomial (Fin r) R) _ a) = φA a :=
    fun a => IsLocalization.lift_eq _ _
  refine ⟨Spec.map (CommRingCat.ofHom φ), ?_⟩
  unfold coordTorusSqHomOn
  rw [spec_map_comp_ofHom, spec_map_ofHom_inj]
  refine coordTorusOn_ringHom_ext R r I (fun c => ?_) (fun j => ?_)
  · simp [coordTorusSqOn_algebraMap, hφ, φA, coordSqAlgHom]
  · simp only [RingHom.comp_apply, coordTorusSqOn_algebraMap, hφ]
    by_cases hj : j ∈ I
    · simp [φA, coordSqAlgHom, hj, w, ← hw0 j, pow_two]
    · simp [φA, coordSqAlgHom, hj, w]

variable {R r I}

/-- **Free and transitive action on lifts (`I`-version).**  Let `Ω` be an algebraically closed
field, `2` a unit in `R`, `x : Spec Ω ⟶ U` and `y0` a lift of `x` through `π_I`.  Then
`v ↦ y0 ≫ σ^v` is a bijection from the sign vectors supported in `I` onto the set of all lifts
of `x`. -/
theorem coordTorusSqHomOn_lifts_bijective [IsAlgClosed Ω] (h2 : IsUnit (2 : R))
    (x y0 : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))
    (hy0 : y0 ≫ coordTorusSqHomOn R r I = x) :
    Function.Bijective (fun v : {v : Fin r → ZMod 2 // ∀ j ∉ I, v j = 0} =>
      (⟨y0 ≫ coordTorusSignVecOn R r I v.1, by
        rw [Category.assoc, coordTorusSignVecOn_comp_sqHom R r I v.2, hy0]⟩ :
        {y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))
          // y ≫ coordTorusSqHomOn R r I = x})) := by
  obtain ⟨φ0, rfl⟩ := exists_ringHom_of_homOn R r I y0
  constructor
  · rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
    have h := congrArg Subtype.val hvw
    simp only [coordTorusSignVecOn, spec_map_comp_ofHom, spec_map_ofHom_inj] at h
    have h2Ω : (2 : Ω) ≠ 0 := by
      let f : R →+* Ω := (φ0.comp (algebraMap (MvPolynomial (Fin r) R) _)).comp
        (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)
      have h3 : IsUnit (f 2) := h2.map f
      rw [map_ofNat] at h3
      exact h3.ne_zero
    refine Subtype.ext (funext fun j => ?_)
    show v j = w j
    by_cases hj : j ∈ I
    · have e := RingHom.congr_fun h (algebraMap (MvPolynomial (Fin r) R) _ (MvPolynomial.X j))
      have hne := ((isUnit_algebraMap_XOn R r I hj).map φ0).ne_zero
      simp only [RingHom.comp_apply, coordTorusSignRingOn_X] at e
      set a := φ0 (algebraMap (MvPolynomial (Fin r) R) (Localization.Away (coordProdOn R r I))
        (MvPolynomial.X j))
      by_cases hv' : v j = 0 <;> by_cases hw' : w j = 0
      · simp [hv', hw']
      · simp only [hv', hw', if_true, if_false, map_neg] at e
        exact absurd ((mul_eq_zero.1 (show (2 : Ω) * a = 0 by linear_combination e)).resolve_left
          h2Ω) hne
      · simp only [hv', hw', if_true, if_false, map_neg] at e
        exact absurd ((mul_eq_zero.1 (show (2 : Ω) * a = 0 by linear_combination -e)).resolve_left
          h2Ω) hne
      · rw [zmod_two_eq_one hv', zmod_two_eq_one hw']
    · simp [hv j hj, hw j hj]
  · rintro ⟨y, hy⟩
    obtain ⟨φ, rfl⟩ := exists_ringHom_of_homOn R r I y
    have h : φ.comp (coordTorusSqOn R r I) = φ0.comp (coordTorusSqOn R r I) := by
      rw [← hy0] at hy
      unfold coordTorusSqHomOn at hy
      rwa [spec_map_comp_ofHom, spec_map_comp_ofHom, spec_map_ofHom_inj] at hy
    obtain ⟨v, hvI, hv⟩ := exists_signVec_of_comp_sqOn R r I φ φ0 h
    refine ⟨⟨v, hvI⟩, Subtype.ext ?_⟩
    simp only [coordTorusSignVecOn, spec_map_comp_ofHom, hv]

/-- Any two lifts of `x` differ by a unique sign vector supported in `I`. -/
theorem existsUnique_signVec_of_liftsOn [IsAlgClosed Ω] (h2 : IsUnit (2 : R))
    (x y0 y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))) 
    (hy0 : y0 ≫ coordTorusSqHomOn R r I = x) (hy : y ≫ coordTorusSqHomOn R r I = x) :
    ∃! v : {v : Fin r → ZMod 2 // ∀ j ∉ I, v j = 0}, y0 ≫ coordTorusSignVecOn R r I v.1 = y := by
  obtain ⟨v, hv⟩ := (coordTorusSqHomOn_lifts_bijective h2 x y0 hy0).2 ⟨y, hy⟩
  refine ⟨v, congrArg Subtype.val hv, fun w hw => ?_⟩
  exact (coordTorusSqHomOn_lifts_bijective h2 x y0 hy0).1
    (Subtype.ext (hw.trans (congrArg Subtype.val hv).symm))

/-- **Transitivity in generator form.**  A set of points of `U` containing a lift `y0` and stable
under the single sign changes `σ_i`, `i ∈ I`, contains every lift of `x` along `π_I`. -/
theorem coordTorusSqHomOn_lifts_gen [IsAlgClosed Ω] (h2 : IsUnit (2 : R))
    (x y0 : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))
    (hy0 : y0 ≫ coordTorusSqHomOn R r I = x)
    (S : Set (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I)))))
    (h0 : y0 ∈ S) (hS : ∀ i ∈ I, ∀ y, y ∈ S → y ≫ coordTorusSignOn R r I i ∈ S)
    (y : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Localization.Away (coordProdOn R r I))))
    (hy : y ≫ coordTorusSqHomOn R r I = x) : y ∈ S := by
  classical
  obtain ⟨⟨v, hv⟩, hvy⟩ := (coordTorusSqHomOn_lifts_bijective h2 x y0 hy0).2 ⟨y, hy⟩
  have hvy' : y0 ≫ coordTorusSignVecOn R r I v = y := congrArg Subtype.val hvy
  rw [← hvy']
  -- induction on a finset containing the support of `v`
  have key : ∀ (s : Finset (Fin r)) (v : Fin r → ZMod 2), s ⊆ I → (∀ j ∉ s, v j = 0) →
      y0 ≫ coordTorusSignVecOn R r I v ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v _ hv
      have : v = 0 := funext fun j => hv j (by simp)
      subst this
      simpa [coordTorusSignVecOn_zero] using h0
    | insert a s ha ih =>
      intro v hsub hv
      have hv' : ∀ j ∉ s, Function.update v a 0 j = 0 := by
        intro j hj
        by_cases hja : j = a
        · subst hja; simp
        · simp only [Function.update_of_ne hja]
          exact hv j (by simp [hja, hj])
      by_cases hva : v a = 0
      · have : Function.update v a 0 = v := Function.update_eq_self_iff.2 hva.symm
        rw [← this]
        exact ih _ ((Finset.subset_insert a s).trans hsub) hv'
      have h1 := hS a (hsub (Finset.mem_insert_self a s)) _
        (ih (Function.update v a 0) ((Finset.subset_insert a s).trans hsub) hv')
      have : coordTorusSignVecOn R r I (Function.update v a 0) ≫ coordTorusSignOn R r I a =
          coordTorusSignVecOn R r I v := by
        unfold coordTorusSignOn
        rw [coordTorusSignVecOn_comp]
        congr 1
        funext j
        by_cases hja : j = a
        · subst hja
          simp [zmod_two_eq_one hva]
        · simp [Function.update_of_ne hja, Pi.single_apply, hja]
      rw [← this, ← Category.assoc]
      exact h1
  exact key I v subset_rfl hv

end Lifts

end ChowlaDraft.Pencil
