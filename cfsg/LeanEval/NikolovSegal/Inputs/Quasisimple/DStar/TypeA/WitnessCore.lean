module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Heisenberg-type pairs in `SL_d(F)`: matrix level (node `qs-dstar-typeA-witness`)

On `Fin d`: `A w` is the weighted cyclic shift `e_j ↦ c_j e_{j+1}` (`c_{d-1} = w`, else `1`),
`Dm ζ = diag(ζ^j)`.  Then `Dm ζ * A w = ζ • (A w * Dm ζ)` when `ζ^d = 1`.
-/

public section

namespace NikolovSegal.Quasisimple.DStar.TypeA

open Matrix

variable {F : Type*} [Field F] {d : ℕ} [NeZero d]

/-- Monomial matrix `e_j ↦ w_j e_{f j}`. -/
@[expose] def mono (f : Fin d → Fin d) (w : Fin d → F) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j => if i = f j then w j else 0

theorem mono_mul (f g : Fin d → Fin d) (w v : Fin d → F) :
    mono f w * mono g v = mono (f ∘ g) (fun j => w (g j) * v j) := by
  ext i j
  simp only [mono, mul_apply, of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (g j)]
  · simp only [if_true, mul_ite, mul_zero, ite_mul, zero_mul]
  · intro k _ hk
    simp [hk]
  · simp

theorem diagonal_mul_mono (δ : Fin d → F) (f : Fin d → Fin d) (w : Fin d → F) :
    diagonal δ * mono f w = mono f (fun j => δ (f j) * w j) := by
  ext i j
  simp only [mono, diagonal_mul, of_apply]
  split_ifs with h <;> simp [h]

theorem mono_mul_diagonal (δ : Fin d → F) (f : Fin d → Fin d) (w : Fin d → F) :
    mono f w * diagonal δ = mono f (fun j => w j * δ j) := by
  ext i j
  simp only [mono, mul_diagonal, of_apply]
  split_ifs <;> simp

/-- The cyclic shift `j ↦ j + k`. -/
@[expose] def sh (k : ℕ) (j : Fin d) : Fin d := ⟨(j.val + k) % d, Nat.mod_lt _ (NeZero.pos d)⟩

/-- Weights: `w` at the last index, `1` elsewhere. -/
@[expose] def wt (w : F) (j : Fin d) : F := if j.val + 1 = d then w else 1

@[expose] def Aw (d : ℕ) [NeZero d] (w : F) : Matrix (Fin d) (Fin d) F := mono (sh 1) (wt w)

@[expose] def Dm (d : ℕ) [NeZero d] (ζ : F) : Matrix (Fin d) (Fin d) F := diagonal fun j =>
    ζ ^ j.val

theorem sh_val (k : ℕ) (j : Fin d) : (sh k j).val = (j.val + k) % d := rfl

theorem Dm_mul_Aw (ζ : F) (hζ : ζ ^ d = 1) (w : F) : Dm d ζ * Aw d w = ζ • (Aw d w * Dm d ζ) := by
  unfold Dm Aw
  rw [diagonal_mul_mono, mono_mul_diagonal]
  ext i j
  simp only [mono, of_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = sh 1 j
  · simp only [h, if_true]
    have key : ζ ^ (sh 1 j).val = ζ * ζ ^ j.val := by
      rw [sh_val]
      by_cases hj : j.val + 1 = d
      · rw [hj, Nat.mod_self, pow_zero, ← pow_succ', hj, hζ]
      · rw [Nat.mod_eq_of_lt (by have := j.2; omega), pow_succ']
    rw [key]; ring
  · simp [h]

theorem finRotate_eq_sh (j : Fin d) : finRotate d j = sh 1 j := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := NeZero.pos d; omega⟩
  apply Fin.ext
  rw [coe_finRotate, sh_val]
  by_cases h : j = Fin.last n
  · subst h; simp
  · have : j.val < n := by
      have := j.2; have h' : j.val ≠ n := fun e => h (Fin.ext e); omega
    rw [if_neg h, Nat.mod_eq_of_lt (by omega)]

theorem Aw_eq_submatrix (w : F) :
    Aw d w = (diagonal (wt w)).submatrix (finRotate d).symm id := by
  ext i j
  simp only [Aw, mono, of_apply, submatrix_apply, id_eq, diagonal_apply]
  have : (i = sh 1 j) ↔ ((finRotate d).symm i = j) := by
    rw [Equiv.symm_apply_eq, finRotate_eq_sh, eq_comm]
  by_cases h : i = sh 1 j
  · rw [if_pos h, if_pos (this.1 h), (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

theorem det_Aw (w : F) : (Aw d w).det = (-1) ^ (d - 1) * w := by
  rw [Aw_eq_submatrix, det_permute, det_diagonal]
  have h1 : (↑(↑(Equiv.Perm.sign (finRotate d).symm) : ℤ) : F) = (-1) ^ (d - 1) := by
    rw [Equiv.Perm.sign_symm, sign_finRotate]
    simp
  rw [h1]
  congr 1
  rw [Finset.prod_eq_single ⟨d - 1, by have := NeZero.pos d; omega⟩]
  · simp [wt, Nat.sub_add_cancel (NeZero.pos d)]
  · intro j _ hj
    have : j.val + 1 ≠ d := by
      intro h; apply hj; apply Fin.ext; simp <;> omega
    simp [wt, this]
  · simp

theorem det_Dm (ζ : F) : (Dm d ζ).det = ζ ^ (∑ j : Fin d, j.val) := by
  simp [Dm, det_diagonal, Finset.prod_pow_eq_pow_sum]

theorem sum_fin_val_mul_two : (∑ j : Fin d, j.val) * 2 = d * (d - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i) d]
  exact Finset.sum_range_id_mul_two d

theorem det_Dm_odd (ζ : F) (hζ : ζ ^ d = 1) (hd : Odd d) : (Dm d ζ).det = 1 := by
  rw [det_Dm]
  obtain ⟨k, hk⟩ := hd
  have h2 := sum_fin_val_mul_two (d := d)
  have : ∑ j : Fin d, j.val = d * k := by
    have : d - 1 = 2 * k := by omega
    rw [this, show d * (2 * k) = (d * k) * 2 by ring] at h2
    omega
  rw [this, pow_mul, hζ, one_pow]

theorem det_Dm_even {h : ℕ} (hd : d = h + h) (ζ : F) (hζ : ζ ^ h = -1) : (Dm d ζ).det = -1 := by
  rw [det_Dm]
  have h2 := sum_fin_val_mul_two (d := d)
  have hpos : 0 < h := by have := NeZero.pos d; omega
  have : ∑ j : Fin d, j.val = h * (d - 1) := by
    have : d * (d - 1) = (h * (d - 1)) * 2 := by rw [hd]; ring
    omega
  rw [this, pow_mul, hζ]
  have : Odd (d - 1) := ⟨h - 1, by omega⟩
  exact this.neg_one_pow

theorem sh_val_of_lt {k : ℕ} {j : Fin d} (h : j.val + k < d) : (sh k j).val = j.val + k := by
  rw [sh_val, Nat.mod_eq_of_lt h]

theorem sh_val_of_ge {k : ℕ} {j : Fin d} (h : d ≤ j.val + k) (hk : k ≤ d) :
    (sh k j).val = j.val + k - d := by
  rw [sh_val]
  have h1 : j.val + k = (j.val + k - d) + d := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := j.2; omega)]
  omega

theorem sh_sh (a b : ℕ) (j : Fin d) : sh a (sh b j) = sh b (sh a j) := by
  apply Fin.ext
  simp only [sh_val]
  rw [Nat.mod_add_mod, Nat.mod_add_mod]
  congr 1
  omega

section Even

instance instNeZeroDouble (h : ℕ) [NeZero h] : NeZero (h + h) :=
  ⟨by have := NeZero.pos h; omega⟩

variable (F) in
/-- Signs: `1` on the first half, `-1` on the second. -/
@[expose] def sg (h : ℕ) [NeZero h] (j : Fin (h + h)) : F := if j.val < h then 1 else -1

/-- `J = A^{h}`: `e_j ↦ e_{j+h}` for `j < h`, `e_j ↦ -e_{j-h}` otherwise. -/
@[expose] def Jm (h : ℕ) [NeZero h] : Matrix (Fin (h + h)) (Fin (h + h)) F := mono (sh h) (sg F h)

theorem Jm_mul_Aw (h : ℕ) [NeZero h] : Jm h * Aw (h + h) (-1 : F) = Aw (h + h) (-1) * Jm h := by
  unfold Jm Aw
  rw [mono_mul, mono_mul]
  have hfun : (sh h ∘ sh 1 : Fin (h + h) → Fin (h + h)) = sh 1 ∘ sh h := by
    funext j; exact sh_sh h 1 j
  rw [hfun]
  congr 1
  funext j
  have hp := NeZero.pos h
  simp only [wt, sg, Function.comp_apply]
  have hj := j.2
  rcases lt_or_ge (j.val + 1) (h + h) with h1 | h1
  · rw [sh_val_of_lt h1]
    rcases lt_or_ge (j.val + h) (h + h) with h2 | h2
    · rw [sh_val_of_lt h2]
      split_ifs <;> first | (exfalso; omega) | simp
    · rw [sh_val_of_ge h2 (by omega)]
      split_ifs <;> first | (exfalso; omega) | simp
  · have : j.val + 1 = h + h := by omega
    have e0 : (sh 1 j).val = 0 := by rw [sh_val_of_ge h1 (by omega)]; omega
    rw [e0]
    have e1 : (sh h j).val = j.val + h - (h + h) := sh_val_of_ge (by omega) (by omega)
    rw [e1]
    split_ifs <;> first | (exfalso; omega) | simp

variable (F) in
@[expose] def Gm (h : ℕ) [NeZero h] (a b : F) : Matrix (Fin (h + h)) (Fin (h + h)) F :=
  a • (1 : Matrix (Fin (h + h)) (Fin (h + h)) F) + b • Jm h

theorem Gm_mul_Aw (h : ℕ) [NeZero h] (a b : F) :
    Gm F h a b * Aw (h + h) (-1 : F) = Aw (h + h) (-1) * Gm F h a b := by
  unfold Gm
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, Jm_mul_Aw]

theorem Jm_cc (h : ℕ) [NeZero h] (u v : Fin h) :
    Jm h (finSumFinEquiv (Sum.inl u)) (finSumFinEquiv (Sum.inl v)) = (0 : F) := by
  have hu := u.2
  have hv := v.2
  simp only [Jm, mono, of_apply, finSumFinEquiv_apply_left]
  rw [if_neg]
  intro hc
  have := congrArg Fin.val hc
  rw [sh_val_of_lt (by simp <;> omega)] at this
  simp at this
  omega

theorem Jm_cn (h : ℕ) [NeZero h] (u v : Fin h) :
    Jm h (finSumFinEquiv (Sum.inl u)) (finSumFinEquiv (Sum.inr v)) =
      (if u = v then -1 else (0 : F)) := by
  have hu := u.2
  have hv := v.2
  simp only [Jm, mono, of_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have e1 : (sh h (Fin.natAdd h v)).val = v.val := by
    rw [sh_val_of_ge (by simp <;> omega) (by omega)]; simp <;> omega
  have e2 : sg F h (Fin.natAdd h v) = -1 := by simp [sg]
  rw [e2]
  by_cases huv : u = v
  · subst huv
    rw [if_pos, if_pos rfl]
    apply Fin.ext; rw [e1]; simp
  · rw [if_neg, if_neg huv]
    intro hc
    apply huv; apply Fin.ext
    have := congrArg Fin.val hc
    rw [e1] at this; simpa using this

theorem Jm_nc (h : ℕ) [NeZero h] (u v : Fin h) :
    Jm h (finSumFinEquiv (Sum.inr u)) (finSumFinEquiv (Sum.inl v)) =
      (if u = v then 1 else (0 : F)) := by
  have hu := u.2
  have hv := v.2
  simp only [Jm, mono, of_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have e1 : (sh h (Fin.castAdd h v)).val = h + v.val := by
    rw [sh_val_of_lt (by simp <;> omega)]; simp <;> omega
  have e2 : sg F h (Fin.castAdd h v) = 1 := by simp [sg]
  rw [e2]
  by_cases huv : u = v
  · subst huv
    rw [if_pos, if_pos rfl]
    apply Fin.ext; rw [e1]; simp <;> omega
  · rw [if_neg, if_neg huv]
    intro hc
    apply huv; apply Fin.ext
    have := congrArg Fin.val hc
    rw [e1] at this; simp at this; omega

theorem Jm_nn (h : ℕ) [NeZero h] (u v : Fin h) :
    Jm h (finSumFinEquiv (Sum.inr u)) (finSumFinEquiv (Sum.inr v)) = (0 : F) := by
  have hu := u.2
  have hv := v.2
  simp only [Jm, mono, of_apply, finSumFinEquiv_apply_right]
  rw [if_neg]
  intro hc
  have := congrArg Fin.val hc
  rw [sh_val_of_ge (by simp <;> omega) (by omega)] at this
  simp at this
  omega

/-- `Fin (h+h) ≃ Fin 2 × Fin h`. -/
@[expose] def psi (h : ℕ) : Fin (h + h) ≃ Fin 2 × Fin h :=
  finSumFinEquiv.symm.trans ((Equiv.boolProdEquivSum (Fin h)).symm.trans
    (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)))

theorem psi_inl (h : ℕ) (u : Fin h) : psi h (finSumFinEquiv (Sum.inl u)) = (0, u) := by
  simp only [psi, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_apply, Prod.map]
  rfl

theorem psi_inr (h : ℕ) (u : Fin h) : psi h (finSumFinEquiv (Sum.inr u)) = (1, u) := by
  simp only [psi, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_apply, Prod.map]
  rfl

theorem Gm_eq_kronecker (h : ℕ) [NeZero h] (a b : F) :
    Gm F h a b = (kroneckerMap (· * ·) !![a, -b; b, a] (1 : Matrix (Fin h) (Fin h) F)).submatrix
      (psi h) (psi h) := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rcases x with u | u <;> rcases y with v | v
  · simp only [Gm, Matrix.add_apply, Matrix.smul_apply, Jm_cc, submatrix_apply, psi_inl,
      kroneckerMap_apply, one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq, smul_eq_mul]
    simp
  · simp only [Gm, Matrix.add_apply, Matrix.smul_apply, Jm_cn, submatrix_apply, psi_inl, psi_inr,
      kroneckerMap_apply, one_apply, EmbeddingLike.apply_eq_iff_eq, smul_eq_mul]
    simp
  · simp only [Gm, Matrix.add_apply, Matrix.smul_apply, Jm_nc, submatrix_apply, psi_inl, psi_inr,
      kroneckerMap_apply, one_apply, EmbeddingLike.apply_eq_iff_eq, smul_eq_mul]
    simp
  · simp only [Gm, Matrix.add_apply, Matrix.smul_apply, Jm_nn, submatrix_apply, psi_inr,
      kroneckerMap_apply, one_apply, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq, smul_eq_mul]
    simp

theorem det_Gm (h : ℕ) [NeZero h] (a b : F) : (Gm F h a b).det = (a ^ 2 + b ^ 2) ^ h := by
  rw [Gm_eq_kronecker, det_submatrix_equiv_self, det_kronecker, det_fin_two_of]
  simp [det_one]
  ring

end Even

theorem exists_sq_add_sq [Finite F] (hodd : Odd (Nat.card F)) (y : F) : ∃ a b : F, a ^ 2 + b ^ 2 =
    y := by
  classical
  haveI := Fintype.ofFinite F
  have h1 : (Polynomial.X ^ 2 : Polynomial F).degree = 2 := Polynomial.degree_X_pow 2
  have h2 : (Polynomial.X ^ 2 - Polynomial.C y : Polynomial F).degree = 2 := by
    rw [Polynomial.degree_sub_C (by rw [Polynomial.degree_X_pow]; norm_num)]
    exact Polynomial.degree_X_pow 2
  have h3 : Fintype.card F % 2 = 1 := by
    rw [Fintype.card_eq_nat_card]; exact Nat.odd_iff.1 hodd
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic h1 h2 h3
  refine ⟨a, b, ?_⟩
  simp at hab
  linear_combination hab

/-- A Heisenberg-type pair in `SL_d(F)` with commutator `ζ`: `B A = ζ • (A B)`. -/
theorem heis_pair [Finite F] (ζ : F) (hζ : IsPrimitiveRoot ζ d) :
    ∃ A B : Matrix (Fin d) (Fin d) F, A.det = 1 ∧ B.det = 1 ∧ B * A = ζ • (A * B) := by
  have hζd : ζ ^ d = 1 := hζ.pow_eq_one
  rcases Nat.even_or_odd d with hd | hd
  · obtain ⟨h, hh⟩ := hd
    have hpos : 0 < h := by have := NeZero.pos d; omega
    haveI : NeZero h := ⟨hpos.ne'⟩
    subst hh
    have hζh : ζ ^ h = -1 := by
      have hsq : (ζ ^ h) ^ 2 = 1 := by rw [← pow_mul, mul_two]; exact hζd
      have hne : ζ ^ h ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hpos.ne' (by omega)
      have hm : (ζ ^ h - 1) * (ζ ^ h + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 hm with h1 | h1
      · exact absurd (sub_eq_zero.1 h1) hne
      · exact eq_neg_of_add_eq_zero_left h1
    have hodd : Odd (Nat.card F) := by
      have : (-1 : F) ≠ 1 := by
        intro h1; rw [h1] at hζh; exact hζ.pow_ne_one_of_pos_of_lt hpos.ne' (by omega) hζh
      have hc : ringChar F ≠ 2 := fun h2 => this (neg_one_eq_one_iff.2 h2)
      haveI := Fintype.ofFinite F
      rw [Nat.card_eq_fintype_card]
      exact Nat.odd_iff.2 (FiniteField.odd_card_of_char_ne_two hc)
    obtain ⟨a, b, hab⟩ := exists_sq_add_sq hodd ζ
    refine ⟨Aw (h + h) (-1), Dm (h + h) ζ * Gm F h a b, ?_, ?_, ?_⟩
    · rw [det_Aw]
      have : Odd (h + h - 1) := ⟨h - 1, by omega⟩
      rw [this.neg_one_pow]; ring
    · rw [det_mul, det_Dm_even rfl ζ hζh, det_Gm, hab, hζh]; ring
    · rw [Matrix.mul_assoc, Gm_mul_Aw, ← Matrix.mul_assoc, Dm_mul_Aw ζ hζd, smul_mul_assoc,
        Matrix.mul_assoc]
  · refine ⟨Aw d 1, Dm d ζ, ?_, det_Dm_odd ζ hζd hd, Dm_mul_Aw ζ hζd 1⟩
    have hev : Even (d - 1) := by obtain ⟨k, hk⟩ := hd; exact ⟨k, by omega⟩
    rw [det_Aw, hev.neg_one_pow]; ring

end NikolovSegal.Quasisimple.DStar.TypeA
