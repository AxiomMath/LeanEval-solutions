module

public import LeanEval.Ore.Lie.ExcResidue.F4Four.PendingDefs

/-!
# F4(4), piece (a): the Levi hom `LSub w →* ModGL F4 K`

`K` has 4 elements, `w ∈ Kˣ`, `w ≠ 1` (so `w³ = 1`).  Part 1: the group structure of `LSub w`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Four

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue.Q2Bit CFSG.LeanEval.Ore.ExcResidue.F4Three

variable {K : Type} [Field K]

theorem w_cube [Finite K] (hK : Nat.card K = 4) (w : Kˣ) : w ^ 3 = 1 := by
  classical
  haveI := Fintype.ofFinite K
  have h : Fintype.card Kˣ = 3 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  rw [← h]
  exact pow_card_eq_one

theorem incG1_injective : Function.Injective (incG1 (K := K)) := fun A B h =>
  Prod.ext (Matrix.SpecialLinearGroup.toGL_injective (congrArg Prod.fst h))
    (Matrix.SpecialLinearGroup.toGL_injective (congrArg Prod.snd h))

/-- conjugation by an element of `GL n` preserves `SL n` -/
@[expose] def cjSL {n : ℕ} (g : GL (Fin n) K) (A : Matrix.SpecialLinearGroup (Fin n) K) :
    Matrix.SpecialLinearGroup (Fin n) K :=
  ⟨(g : Matrix (Fin n) (Fin n) K) * A * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K), by
    have h : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    rw [Matrix.det_mul, Matrix.det_mul, A.2, mul_one, ← Matrix.det_mul, h, Matrix.det_one]⟩

theorem cjSL_coe {n : ℕ} (g : GL (Fin n) K) (A : Matrix.SpecialLinearGroup (Fin n) K) :
    ((cjSL g A : Matrix.SpecialLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      (g : Matrix (Fin n) (Fin n) K) * A * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := rfl

/-- conjugation by `g` as an endomorphism of `SL n` -/
@[expose] def cjSLhom {n : ℕ} (g : GL (Fin n) K) :
    Matrix.SpecialLinearGroup (Fin n) K →* Matrix.SpecialLinearGroup (Fin n) K :=
  MonoidHom.mk' (cjSL g) (by
    intro A B
    refine Subtype.ext ?_
    have h : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    rw [Matrix.SpecialLinearGroup.coe_mul, cjSL_coe, cjSL_coe, cjSL_coe]
    calc (g : Matrix (Fin n) (Fin n) K) * ((A : Matrix (Fin n) (Fin n) K) * B) *
          ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
        = (g : Matrix (Fin n) (Fin n) K) * A * (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *
            (g : Matrix (Fin n) (Fin n) K)) * B * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
          rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc])

/-- conjugation on `G1` by an element of `Amb` -/
@[expose] def cj (g : Amb K) : G1 K →* G1 K := (cjSLhom g.1).prodMap (cjSLhom g.2)

theorem incG1_cj (g : Amb K) (P : G1 K) : incG1 (cj g P) = g * incG1 P * g⁻¹ := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · show ((cjSL g.1 P.1 : Matrix.SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = _
    rw [cjSL_coe]; rfl
  · show ((cjSL g.2 P.2 : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = _
    rw [cjSL_coe]; rfl

theorem cj_mul (g h : Amb K) (P : G1 K) : cj (g * h) P = cj g (cj h P) := by
  apply incG1_injective
  rw [incG1_cj, incG1_cj, incG1_cj]; group

theorem cj_one (P : G1 K) : cj (1 : Amb K) P = P := by
  apply incG1_injective
  rw [incG1_cj]; simp

section zpow

variable (w : Kˣ)

theorem zD1_val : (((zD w).1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
    Matrix.diagonal ![1, 1, ((w⁻¹ : Kˣ) : K)] := rfl

theorem zD2_val : (((zD w).2 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
    Matrix.diagonal ![((w⁻¹ : Kˣ) : K), 1] := rfl

theorem zD_pow_fst_val (a : ℕ) : ((((zD w) ^ a).1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
    Matrix.diagonal ![1, 1, ((w⁻¹ : Kˣ) : K) ^ a] := by
  induction a with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  | succ a ih =>
    rw [pow_succ, Prod.fst_mul, Units.val_mul, ih, zD1_val, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i; fin_cases i <;> simp [pow_succ]

theorem zD_pow_snd_val (a : ℕ) : ((((zD w) ^ a).2 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
    Matrix.diagonal ![((w⁻¹ : Kˣ) : K) ^ a, 1] := by
  induction a with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  | succ a ih =>
    rw [pow_succ, Prod.snd_mul, Units.val_mul, ih, zD2_val, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i; fin_cases i <;> simp [pow_succ]

theorem zD_cube (hw3 : w ^ 3 = 1) : zD w ^ 3 = 1 := by
  have h3 : (((w⁻¹ : Kˣ) : K)) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hw3]; simp
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · show ((((zD w) ^ 3).1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = 1
    rw [zD_pow_fst_val, h3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  · show ((((zD w) ^ 3).2 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1
    rw [zD_pow_snd_val, h3]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- determinant of the first component of `zD ^ a` -/
theorem det_zD_pow (a : ℕ) :
    ((((zD w) ^ a).1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det = ((w⁻¹ : Kˣ) : K) ^ a := by
  rw [zD_pow_fst_val, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

end zpow

section decomp

variable (w : Kˣ)

theorem elt_mul (P Q : G1 K) (k l : ℕ) :
    elt w (P, k) * elt w (Q, l) = elt w (P * cj (zD w ^ k) Q, k + l) := by
  unfold elt
  simp only [map_mul, incG1_cj, pow_add]
  group

theorem elt_mod (hw3 : w ^ 3 = 1) (P : G1 K) (k : ℕ) : elt w (P, k) = elt w (P, k % 3) := by
  unfold elt
  congr 1
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, zD_cube w hw3, one_pow, one_mul]

theorem exists_dec (hw3 : w ^ 3 = 1) (g : Amb K) (hg : g ∈ LSub w) :
    ∃ P : G1 K, ∃ a : ℕ, a < 3 ∧ g = elt w (P, a) := by
  have key : ∃ P : G1 K, ∃ k : ℕ, g = elt w (P, k) := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨P, rfl⟩ | hx
      · exact ⟨P, 0, by simp [elt]⟩
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact ⟨1, 1, by simp [elt]⟩
    | one => exact ⟨1, 0, by simp [elt]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨P, k, rfl⟩ := hx
      obtain ⟨Q, l, rfl⟩ := hy
      exact ⟨_, _, elt_mul w P Q k l⟩
    | inv x _ hx =>
      obtain ⟨P, k, rfl⟩ := hx
      have h2 : (zD w ^ k)⁻¹ = zD w ^ (2 * k) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_add, show k + 2 * k = 3 * k by ring, pow_mul,
          zD_cube w hw3, one_pow]
      refine ⟨cj (zD w ^ (2 * k)) P⁻¹, 2 * k, ?_⟩
      show (incG1 P * zD w ^ k)⁻¹ = incG1 (cj (zD w ^ (2 * k)) P⁻¹) * zD w ^ (2 * k)
      rw [mul_inv_rev, h2, incG1_cj, map_inv]
      group
  obtain ⟨P, k, rfl⟩ := key
  exact ⟨P, k % 3, Nat.mod_lt _ (by norm_num), elt_mod w hw3 P k⟩

theorem unit_pow_inj (u : Kˣ) (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) {a b : ℕ} (ha : a < 3) (hb : b < 3)
    (h : u ^ a = u ^ b) : a = b := by
  have h2 : u ^ 2 = 1 → u = 1 := fun h2 => by
    calc u = u ^ 3 * (u ^ 2)⁻¹ := by group
      _ = 1 := by rw [hu3, h2]; simp
  have h12 : u = u ^ 2 → u = 1 := fun h12 => by
    have h' : u * 1 = u * u := by rw [mul_one]; nth_rewrite 1 [h12]; rw [pow_two]
    exact (mul_left_cancel h').symm
  interval_cases a <;> interval_cases b
  · rfl
  · exact absurd (by simpa using h.symm) hu1
  · exact absurd (h2 (by simpa using h.symm)) hu1
  · exact absurd (by simpa using h) hu1
  · rfl
  · exact absurd (h12 (by simpa using h)) hu1
  · exact absurd (h2 (by simpa using h)) hu1
  · exact absurd (h12 (by simpa using h.symm)) hu1
  · rfl

theorem elt_inj (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) {P Q : G1 K} {a b : ℕ} (ha : a < 3) (hb : b < 3)
    (h : elt w (P, a) = elt w (Q, b)) : P = Q ∧ a = b := by
  have hdet := congrArg (fun g : Amb K => ((g.1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det) h
  simp only [elt, Prod.fst_mul, Units.val_mul, Matrix.det_mul] at hdet
  have hP : ((incG1 P).1 : Matrix (Fin 3) (Fin 3) K).det = 1 := P.1.2
  have hQ : ((incG1 Q).1 : Matrix (Fin 3) (Fin 3) K).det = 1 := Q.1.2
  rw [hP, hQ, one_mul, one_mul, det_zD_pow, det_zD_pow] at hdet
  have hu : (w⁻¹) ^ a = (w⁻¹) ^ b := Units.ext (by simpa using hdet)
  have hab : a = b := unit_pow_inj (w⁻¹) (by rw [inv_pow, hw3]; simp) (by simpa using hw1) ha hb hu
  subst hab
  refine ⟨incG1_injective ?_, rfl⟩
  have := h
  simp only [elt] at this
  exact mul_right_cancel this

end decomp

section ext

variable {M : Type} [Group M] (w : Kˣ) (hw3 : w ^ 3 = 1) (hw1 : w ≠ 1) (ρ : G1 K →* M) (t : M)
  (ht3 : t ^ 3 = 1) (hrel : ∀ P, t * ρ P * t⁻¹ = ρ (cj (zD w) P))

include hrel in
theorem rel_pow (k : ℕ) (P : G1 K) : t ^ k * ρ P * (t ^ k)⁻¹ = ρ (cj (zD w ^ k) P) := by
  induction k generalizing P with
  | zero => simp [cj_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, cj_mul, mul_inv_rev]
    calc t ^ k * t * ρ P * (t⁻¹ * (t ^ k)⁻¹)
        = t ^ k * (t * ρ P * t⁻¹) * (t ^ k)⁻¹ := by group
      _ = _ := by rw [hrel, ih]

include ht3 in
theorem pow_mod3 (k : ℕ) : t ^ (k % 3) = t ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, ht3, one_pow, one_mul]

include hw3 hw1 ht3 hrel in
theorem exists_ext_hom :
    ∃ π : LSub w →* M,
      (∀ P, π ⟨incG1 P, Subgroup.subset_closure (Or.inl ⟨P, rfl⟩)⟩ = ρ P) ∧
      π ⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ = t ∧
      ∀ g, ∃ P k, π g = ρ P * t ^ k := by
  classical
  have hex := fun g : LSub w => exists_dec w hw3 g.1 g.2
  let P0 : LSub w → G1 K := fun g => Classical.choose (hex g)
  let a0 : LSub w → ℕ := fun g => Classical.choose (Classical.choose_spec (hex g))
  have spec : ∀ g : LSub w, a0 g < 3 ∧ g.1 = elt w (P0 g, a0 g) :=
    fun g => Classical.choose_spec (Classical.choose_spec (hex g))
  let f : LSub w → M := fun g => ρ (P0 g) * t ^ a0 g
  have f_elt : ∀ (g : LSub w) (P : G1 K) (a : ℕ), a < 3 → g.1 = elt w (P, a) →
      f g = ρ P * t ^ a := by
    intro g P a ha hg
    obtain ⟨h1, h2⟩ := spec g
    obtain ⟨e1, e2⟩ := elt_inj w hw3 hw1 h1 ha (h2.symm.trans hg)
    simp only [f]; rw [e1, e2]
  refine ⟨MonoidHom.mk' f ?_, ?_, ?_, ?_⟩
  · intro g h
    obtain ⟨hg1, hg2⟩ := spec g
    obtain ⟨hh1, hh2⟩ := spec h
    have hgh : (g * h).1 = elt w (P0 g * cj (zD w ^ a0 g) (P0 h), (a0 g + a0 h) % 3) := by
      rw [Subgroup.coe_mul, hg2, hh2, elt_mul, elt_mod w hw3]
    rw [f_elt (g * h) _ _ (Nat.mod_lt _ (by norm_num)) hgh]
    show _ = f g * f h
    simp only [f, map_mul, pow_mod3 t ht3]
    rw [← rel_pow w ρ t hrel (a0 g) (P0 h), pow_add]
    group
  · intro P
    show f _ = _
    rw [f_elt _ P 0 (by norm_num) (by simp [elt]), pow_zero, mul_one]
  · show f _ = t
    rw [f_elt _ 1 1 (by norm_num) (by simp [elt]), map_one, one_mul, pow_one]
  · intro g
    exact ⟨P0 g, a0 g, rfl⟩

end ext

section conjtv

variable (w : Kˣ)

theorem zD1_inv_val : ((((zD w).1)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
    Matrix.diagonal ![1, 1, (w : K)] := by
  have hgd : (((zD w).1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
      Matrix.diagonal ![1, 1, (w : K)] = 1 := by
    rw [zD1_val, Matrix.diagonal_mul_diagonal]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]
  have hgi : ((((zD w).1)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
      (((zD w).1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  calc ((((zD w).1)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)
      = ((((zD w).1)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) *
          ((((zD w).1 : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * Matrix.diagonal ![1, 1, (w : K)]) := by
        rw [hgd, Matrix.mul_one]
    _ = Matrix.diagonal ![1, 1, (w : K)] := by rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]

theorem zD2_inv_val : ((((zD w).2)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
    Matrix.diagonal ![(w : K), 1] := by
  have hgd : (((zD w).2 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      Matrix.diagonal ![(w : K), 1] = 1 := by
    rw [zD2_val, Matrix.diagonal_mul_diagonal]
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]
  have hgi : ((((zD w).2)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      (((zD w).2 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; rfl
  calc ((((zD w).2)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
      = ((((zD w).2)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
          ((((zD w).2 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Matrix.diagonal ![(w : K), 1]) := by
        rw [hgd, Matrix.mul_one]
    _ = Matrix.diagonal ![(w : K), 1] := by rw [← Matrix.mul_assoc, hgi, Matrix.one_mul]

/-- exponent table of `z = h_{α3}(w)` on the root groups of the `A₂` path -/
@[expose] def eA2 : Fin 3 → Fin 3 → ℤ := ![![0, 0, -2], ![0, 0, -2], ![2, 2, 0]]
/-- ... and of the `A₁` path -/
@[expose] def eA1 : Fin 2 → Fin 2 → ℤ := ![![0, -1], ![1, 0]]

theorem expo_A2_val (i k : Fin 3) (h : i ≠ k) :
    (∑ j, Tag.F4.cartan 2 j * pathRoot nodeF4A2 i k j) = eA2 i k := by
  rw [show (∑ j : Fin Tag.F4.rank, Tag.F4.cartan 2 j * pathRoot nodeF4A2 i k j) =
    Tag.F4.cartan 2 0 * pathRoot nodeF4A2 i k 0 + Tag.F4.cartan 2 1 * pathRoot nodeF4A2 i k 1 +
    Tag.F4.cartan 2 2 * pathRoot nodeF4A2 i k 2 + Tag.F4.cartan 2 3 * pathRoot nodeF4A2 i k 3 from
    Fin.sum_univ_four _]
  fin_cases i <;> fin_cases k <;> simp at h <;>
    simp [pathRoot, nodeF4A2, Tag.cartan, eA2, Finset.sum_apply, Pi.single_apply, Fin.sum_univ_succ]
  all_goals decide

theorem expo_A1_val (i k : Fin 2) (h : i ≠ k) :
    (∑ j, Tag.F4.cartan 2 j * pathRoot nodeF4A1 i k j) = eA1 i k := by
  rw [show (∑ j : Fin Tag.F4.rank, Tag.F4.cartan 2 j * pathRoot nodeF4A1 i k j) =
    Tag.F4.cartan 2 0 * pathRoot nodeF4A1 i k 0 + Tag.F4.cartan 2 1 * pathRoot nodeF4A1 i k 1 +
    Tag.F4.cartan 2 2 * pathRoot nodeF4A1 i k 2 + Tag.F4.cartan 2 3 * pathRoot nodeF4A1 i k 3 from
    Fin.sum_univ_four _]
  fin_cases i <;> fin_cases k <;> simp at h <;>
    simp [pathRoot, nodeF4A1, Tag.cartan, eA1, Finset.sum_apply, Pi.single_apply, Fin.sum_univ_succ]
  all_goals decide

theorem wz_units (hw3 : w ^ 3 = 1) :
    w ^ (-2 : ℤ) = w ∧ w ^ (2 : ℤ) = w⁻¹ ∧ w ^ (-1 : ℤ) = w⁻¹ ∧ w ^ (1 : ℤ) = w ∧
    w ^ (0 : ℤ) = 1 := by
  have hinv : w⁻¹ = w ^ 2 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ']; exact hw3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zpow_neg, zpow_ofNat, ← hinv]; simp
  · rw [zpow_ofNat, hinv]
  · rw [zpow_neg, zpow_one]
  · rw [zpow_one]
  · rw [zpow_zero]

theorem cj1_tv (hw3 : w ^ 3 = 1) (i j : Fin 3) (hij : i ≠ j) (c : K) :
    cjSL (zD w).1 (Matrix.SpecialLinearGroup.transvection hij c) =
      Matrix.SpecialLinearGroup.transvection hij (((w ^ eA2 i j : Kˣ) : K) * c) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := wz_units w hw3
  refine Subtype.ext ?_
  rw [cjSL_coe, zD1_val, zD1_inv_val]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [eA2, e1, e2, e3, e4, e5, Matrix.SpecialLinearGroup.transvection, Matrix.transvection,
        Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal, mul_comm]

theorem cj2_tv (hw3 : w ^ 3 = 1) (i j : Fin 2) (hij : i ≠ j) (c : K) :
    cjSL (zD w).2 (Matrix.SpecialLinearGroup.transvection hij c) =
      Matrix.SpecialLinearGroup.transvection hij (((w ^ eA1 i j : Kˣ) : K) * c) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := wz_units w hw3
  refine Subtype.ext ?_
  rw [cjSL_coe, zD2_val, zD2_inv_val]
  fin_cases i <;> fin_cases j <;> simp at hij <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [eA1, e1, e2, e3, e4, e5, Matrix.SpecialLinearGroup.transvection, Matrix.transvection,
        Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, mul_comm]

end conjtv

section final

variable [Finite K] (w : Kˣ)

theorem conj_pi1 (hw3 : w ^ 3 = 1) {ε₁ : Fin 3 → Fin 3 → ℤ}
    {π₁ : Matrix.SpecialLinearGroup (Fin 3) K →* ModGL Tag.F4 K} (h₁ : PathHomSpec nodeF4A2 ε₁ π₁)
    (A : Matrix.SpecialLinearGroup (Fin 3) K) :
    torusElt Tag.F4 K 2 w * π₁ A * (torusElt Tag.F4 K 2 w)⁻¹ = π₁ (cjSL (zD w).1 A) := by
  have key : (MulAut.conj (torusElt Tag.F4 K 2 w)).toMonoidHom.comp π₁ =
      π₁.comp (cjSLhom (zD w).1) := by
    refine MonoidHom.eq_of_eqOn_dense
      (CFSG.ClassicalGroups.SpecialLinear.closure_transvection_eq_top (ι := Fin 3) (K := K)) ?_
    rintro _ ⟨i, j, hij, c, rfl⟩
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulAut.conj_apply]
    show _ = π₁ (cjSL (zD w).1 _)
    rw [cj1_tv w hw3 i j hij, h₁.2 i j hij, h₁.2 i j hij,
      root_torus_conjugation 2 (pathRoot_isRoot isPath_F4A2 hij), expo_A2_val i j hij]
    congr 1
    ring
  have := DFunLike.congr_fun key A
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at this
  exact this

theorem conj_pi2 (hw3 : w ^ 3 = 1) {ε₂ : Fin 2 → Fin 2 → ℤ}
    {π₂ : Matrix.SpecialLinearGroup (Fin 2) K →* ModGL Tag.F4 K} (h₂ : PathHomSpec nodeF4A1 ε₂ π₂)
    (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    torusElt Tag.F4 K 2 w * π₂ A * (torusElt Tag.F4 K 2 w)⁻¹ = π₂ (cjSL (zD w).2 A) := by
  have key : (MulAut.conj (torusElt Tag.F4 K 2 w)).toMonoidHom.comp π₂ =
      π₂.comp (cjSLhom (zD w).2) := by
    refine MonoidHom.eq_of_eqOn_dense
      (CFSG.ClassicalGroups.SpecialLinear.closure_transvection_eq_top (ι := Fin 2) (K := K)) ?_
    rintro _ ⟨i, j, hij, c, rfl⟩
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      MulAut.conj_apply]
    show _ = π₂ (cjSL (zD w).2 _)
    rw [cj2_tv w hw3 i j hij, h₂.2 i j hij, h₂.2 i j hij,
      root_torus_conjugation 2 (pathRoot_isRoot isPath_F4A1 hij), expo_A1_val i j hij]
    congr 1
    ring
  have := DFunLike.congr_fun key A
  simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at this
  exact this

theorem torus_pow (n : ℕ) : (torusElt Tag.F4 K 2 w) ^ n = torusElt Tag.F4 K 2 (w ^ n) := by
  induction n with
  | zero => simp [torusElt_one]
  | succ n ih => rw [pow_succ, ih, ← torusElt_mul, pow_succ]

/-- **(a)** the Levi hom `LSub w →* ModGL F4 K` (`|K| = 4`, `w ≠ 1`). -/
theorem exists_leviHom_F4four' (hK : Nat.card K = 4) (hw : w ≠ 1) :
    ∃ π : LSub w →* ModGL Tag.F4 K,
      NormG1K ((π.comp ((incG1 (K := K)).codRestrict (LSub w)
        fun A => Subgroup.subset_closure (Or.inl ⟨A, rfl⟩)))) ∧
      TwoHomSpec nodeF4A2 nodeF4A1 ((π.comp ((incG1 (K := K)).codRestrict (LSub w)
        fun A => Subgroup.subset_closure (Or.inl ⟨A, rfl⟩)))) ∧
      π ⟨zD w, Subgroup.subset_closure (Or.inr rfl)⟩ = torusElt Tag.F4 K 2 w ∧
      ∀ c, π c ∈ parabolicLevi Tag.F4 K Ja := by
  have hw3 := w_cube hK w
  obtain ⟨ε₁, π₁, h₁, hx₁, hy₁⟩ := path_hom_ct_norm (K := K) isPath_F4A2 pathRootsOK_F4A2
    (Or.inl (by decide))
  obtain ⟨ε₂, π₂, h₂, hx₂, hy₂⟩ := path_hom_ct_norm (K := K) isPath_F4A1 pathRootsOK_F4A1
    (Or.inl (by decide))
  have hc12 : ∀ A B, Commute (π₁ A) (π₂ B) := fun A B =>
    closure_commute_of_gens (fun x hx y hy => pathGens_commute isPath_F4A2 isPath_F4A1 orth_F4A.1
      orth_F4A.2 pathRoots2OK_F4A hx hy) (path_range_le_closure (by decide) h₁ A)
      (path_range_le_closure (by decide) h₂ B)
  let ρ : G1 K →* ModGL Tag.F4 K := MonoidHom.noncommCoprod π₁ π₂ hc12
  have hρ : ∀ A B, ρ (A, B) = π₁ A * π₂ B := fun A B => MonoidHom.noncommCoprod_apply _ _ _ _
  set t := torusElt Tag.F4 K 2 w with ht
  have ht3 : t ^ 3 = 1 := by rw [ht, torus_pow, hw3, torusElt_one]
  have hrel : ∀ P : G1 K, t * ρ P * t⁻¹ = ρ (cj (zD w) P) := by
    rintro ⟨A, B⟩
    show t * ρ (A, B) * t⁻¹ = ρ (cjSL (zD w).1 A, cjSL (zD w).2 B)
    have c1 := conj_pi1 w hw3 h₁ A
    have c2 := conj_pi2 w hw3 h₂ B
    rw [← ht] at c1 c2
    rw [hρ, hρ, ← c1, ← c2]
    group
  obtain ⟨π, hπ1, hπ2, hπ3⟩ := exists_ext_hom w hw3 hw ρ t ht3 hrel
  have hcomp : (π.comp ((incG1 (K := K)).codRestrict (LSub w)
      fun A => Subgroup.subset_closure (Or.inl ⟨A, rfl⟩))) = ρ := by
    ext P : 1
    exact hπ1 P
  refine ⟨π, ?_, ?_, hπ2, ?_⟩
  · rw [hcomp]
    refine ⟨fun i c => ?_, fun i c => ?_, fun i c => ?_, fun i c => ?_⟩
    · rw [hρ, hx₁, map_one, mul_one]
    · rw [hρ, hy₁, map_one, mul_one]
    · rw [hρ, hx₂, map_one, one_mul]
    · rw [hρ, hy₂, map_one, one_mul]
  · rw [hcomp]
    exact ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hρ⟩
  · intro c
    obtain ⟨⟨A, B⟩, k, hk⟩ := hπ3 c
    rw [hk, hρ]
    have htJ : t ∈ parabolicLevi Tag.F4 K Ja :=
      torusGroup_le_parabolicLevi _ (torusElt_mem_torusGroup 2 _)
    exact mul_mem (mul_mem (parabolicLevi_mono Set.subset_union_left
      (path_hom_mem_levi isPath_F4A2 h₁ A)) (parabolicLevi_mono Set.subset_union_right
      (path_hom_mem_levi isPath_F4A1 h₂ B))) (pow_mem htJ k)

end final

end CFSG.LeanEval.Ore.ExcResidue.F4Four
