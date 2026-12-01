module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.CoverF4four

/-!
# F4(4), piece (e): transfer of the GF4 cover to a field `K` with 4 elements
-/

public noncomputable section

open scoped Matrix

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.LeanEval.Ore.ExcResidue

variable {K : Type} [Field K] {R : Type} [Field R]

/-- `G1` mapped along a ring hom -/
@[expose] def mapG1 (f : R →+* K) : G1 R →* G1 K :=
  (Matrix.SpecialLinearGroup.map f).prodMap (Matrix.SpecialLinearGroup.map f)

/-- `Amb` mapped along a ring hom -/
@[expose] def mapAmb (f : R →+* K) : Amb R →* Amb K :=
  (Matrix.GeneralLinearGroup.map f).prodMap (Matrix.GeneralLinearGroup.map f)

lemma mapAmb_fst_coe (f : GF4 →+* K) (x : Amb GF4) :
    ((mapAmb f x).1 : Matrix (Fin 3) (Fin 3) K) = f.mapMatrix (x.1 : Matrix (Fin 3) (Fin 3) GF4) := rfl

lemma mapAmb_snd_coe (f : GF4 →+* K) (x : Amb GF4) :
    ((mapAmb f x).2 : Matrix (Fin 2) (Fin 2) K) = f.mapMatrix (x.2 : Matrix (Fin 2) (Fin 2) GF4) := rfl

lemma map_incG1 (f : GF4 →+* K) (P : G1 GF4) : mapAmb f (incG1 P) = incG1 (mapG1 f P) := by
  apply Prod.ext <;> apply Units.ext <;> rfl

lemma map_zD (f : GF4 →+* K) (w : GF4ˣ) : mapAmb f (zD w) = zD (Units.map (f : GF4 →* K) w) := by
  apply Prod.ext
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mapAmb, zD, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.diagonal]
  · apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mapAmb, zD, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.diagonal]

lemma map_elt (f : GF4 →+* K) (w : GF4ˣ) (P : G1 GF4) (n : ℕ) :
    mapAmb f (elt w (P, n)) = elt (Units.map (f : GF4 →* K) w) (mapG1 f P, n) := by
  simp [elt, map_mul, map_pow, map_incG1, map_zD]

lemma map_Wm (f : GF4 →+* K) : f.mapMatrix (Wm : Matrix (Fin 3) (Fin 3) GF4) = Wm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Wm]

lemma map_theta (f : GF4 →+* K) (x : Amb GF4) : mapAmb f (theta x) = theta (mapAmb f x) := by
  apply Prod.ext
  · apply Units.ext
    show f.mapMatrix ((phi1 x.1 : GL (Fin 3) GF4) : Matrix (Fin 3) (Fin 3) GF4) =
      ((phi1 (Matrix.GeneralLinearGroup.map f x.1) : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)
    rw [phi1_coe, phi1_coe]
    have hinv : (((Matrix.GeneralLinearGroup.map f x.1)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
        f.mapMatrix ((x.1⁻¹ : GL (Fin 3) GF4) : Matrix (Fin 3) (Fin 3) GF4) := by
      rw [← map_inv]; rfl
    rw [hinv, map_mul, map_mul, map_Wm, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      Matrix.transpose_map]
  · apply Units.ext
    show f.mapMatrix (((x.2 * scalGL (Matrix.GeneralLinearGroup.det x.2 ^ 2) : GL (Fin 2) GF4)) :
        Matrix (Fin 2) (Fin 2) GF4) =
      (((Matrix.GeneralLinearGroup.map f x.2) *
        scalGL (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f x.2) ^ 2) : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K)
    rw [Units.val_mul, Units.val_mul, scalGL_coe, scalGL_coe, map_mul]
    congr 1
    · have hd : (((Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map f x.2)) ^ 2 : Kˣ) : K) =
          f (((Matrix.GeneralLinearGroup.det x.2) ^ 2 : GF4ˣ) : GF4) := by
        simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_pow_eq_pow_val]
        rw [map_pow]
        congr 1
        exact (RingHom.map_det f _).symm
      rw [hd]
      ext i j
      simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
      split_ifs <;> simp

lemma map_partnerT (f : GF4 →+* K) (opt : Bool) (x : Amb GF4) :
    mapAmb f (partnerT opt x) = partnerT opt (mapAmb f x) := by
  cases opt <;> simp [partnerT, map_inv, map_theta]

/-- the sources over `K` -/
@[expose] def srcK (f : GF4 →+* K) : List (G1 K × ℕ) := srcGF4.map fun s => (mapG1 f s.1, s.2)

theorem cover_F4four_K [Fintype K] (hK : Fintype.card K = 4) (e : GF4 ≃+* K) :
    ∀ (A : G1 K) (a : ℕ), a < 3 → ∃ s ∈ srcK (e : GF4 →+* K), ∃ opt : Bool, ∃ P Q : G1 K × ℕ,
      elt (Units.map (e : GF4 →* K) wG) (A, a) =
        elt (Units.map (e : GF4 →* K) wG) P * elt (Units.map (e : GF4 →* K) wG) s *
          (elt (Units.map (e : GF4 →* K) wG) P)⁻¹ *
        (elt (Units.map (e : GF4 →* K) wG) Q * partnerT opt (elt (Units.map (e : GF4 →* K) wG) s) *
          (elt (Units.map (e : GF4 →* K) wG) Q)⁻¹) := by
  intro A a ha
  set A' : G1 GF4 := mapG1 (e.symm : K →+* GF4) A with hA'
  have hA : mapG1 (e : GF4 →+* K) A' = A := by
    apply Prod.ext
    · ext i j; simp [mapG1, hA']
    · ext i j; simp [mapG1, hA']
  obtain ⟨⟨s1, sn⟩, hs, opt, ⟨P1, Pn⟩, ⟨Q1, Qn⟩, h⟩ := cover_F4four_GF4 A' a ha
  refine ⟨(mapG1 (e : GF4 →+* K) s1, sn), List.mem_map.mpr ⟨_, hs, rfl⟩, opt,
    (mapG1 (e : GF4 →+* K) P1, Pn), (mapG1 (e : GF4 →+* K) Q1, Qn), ?_⟩
  have h2 := congrArg (mapAmb (e : GF4 →+* K)) h
  simp only [map_mul, map_inv, map_elt, map_partnerT] at h2
  rw [hA] at h2
  exact h2

/-- the Frobenius-type automorphism of `GF4` swapping `w` and `w²` -/
@[expose] def sigmaG : GF4 ≃+* GF4 where
  toFun x := match x with | GF4.z => GF4.z | GF4.o => GF4.o | GF4.w => GF4.v | GF4.v => GF4.w
  invFun x := match x with | GF4.z => GF4.z | GF4.o => GF4.o | GF4.w => GF4.v | GF4.v => GF4.w
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide

lemma sigmaG_wG : Units.map (sigmaG : GF4 →* GF4) wG = wG⁻¹ := by
  apply Units.ext; decide

/-- a ring isomorphism `GF4 ≃+* K` sending `wG` to any prescribed element of order 3 -/
theorem exists_iso_w [Fintype K] (hK : Fintype.card K = 4) (w : Kˣ) (hw1 : w ≠ 1) (hw3 : w ^ 3 = 1) :
    ∃ e : GF4 ≃+* K, Units.map (e : GF4 →* K) wG = w := by
  classical
  obtain ⟨e0⟩ : Nonempty (GF4 ≃+* K) :=
    ⟨FiniteField.ringEquivOfCardEq (by rw [hK]; exact GF4.card_eq.symm)⟩
  have hcard : Fintype.card Kˣ = 3 := by
    rw [Fintype.card_units, hK]
  have hord : orderOf w = 3 := orderOf_eq_prime hw3 hw1
  set u : Kˣ := Units.map (e0 : GF4 →* K) wG with hu
  have hu1 : u ≠ 1 := by
    intro h
    have : wG = 1 := by
      apply Units.map_injective (f := (e0 : GF4 →* K)) e0.injective
      simpa [hu] using h
    exact absurd (congrArg Units.val this) (by decide)
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have htop : Subgroup.zpowers w = ⊤ :=
    zpowers_eq_top_of_prime_card (p := 3) (by rw [Nat.card_eq_fintype_card]; exact hcard) hw1
  obtain ⟨k, hk⟩ : u ∈ Subgroup.zpowers w := by rw [htop]; exact Subgroup.mem_top _
  have hk' : w ^ (k % 3) = u := by
    have := zpow_mod_orderOf w k
    rw [hord] at this
    rw [← hk]; simpa using this
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · rw [hr, zpow_zero] at hk'; exact absurd hk'.symm hu1
  · rw [hr, zpow_one] at hk'; exact ⟨e0, hu.symm.trans hk'.symm⟩
  · rw [hr] at hk'
    refine ⟨sigmaG.trans e0, ?_⟩
    have huw : u * w = 1 := by
      rw [← hk']
      have : w ^ (2 : ℤ) = w ^ 2 := by norm_cast
      rw [this, ← pow_succ]; exact hw3
    have h2 : Units.map ((sigmaG.trans e0 : GF4 ≃+* K) : GF4 →* K) wG = Units.map (e0 : GF4 →* K) (wG⁻¹) := by
      rw [← sigmaG_wG]; rfl
    rw [h2, map_inv, ← hu]
    exact inv_eq_of_mul_eq_one_right huw

theorem cover_F4four_Kw [Fintype K] (hK : Fintype.card K = 4) (w : Kˣ) (hw1 : w ≠ 1) (hw3 : w ^ 3 = 1) :
    ∃ e : GF4 ≃+* K, ∀ (A : G1 K) (a : ℕ), a < 3 → ∃ s ∈ srcK (e : GF4 →+* K), ∃ opt : Bool,
      ∃ P Q : G1 K × ℕ,
      elt w (A, a) = elt w P * elt w s * (elt w P)⁻¹ *
        (elt w Q * partnerT opt (elt w s) * (elt w Q)⁻¹) := by
  obtain ⟨e, he⟩ := exists_iso_w hK w hw1 hw3
  exact ⟨e, he ▸ cover_F4four_K hK e⟩

end CFSG.LeanEval.Ore.ExcResidue.F4Four
