module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.NF

/-!
# Concrete computations of the combined move in normal form
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- the matrix unit `E_{ij}` -/
@[expose] def Eu (i j : Fin n) : Matrix (Fin n) (Fin n) K := Matrix.single i j 1

lemma Eu_mul_Eu_same (i j k : Fin n) : (Eu i j : Matrix (Fin n) (Fin n) K) * Eu j k = Eu i k := by
  simp [Eu, Matrix.single_mul_single_same]

lemma Eu_mul_Eu_ne {i j k l : Fin n} (h : j ≠ k) : (Eu i j : Matrix (Fin n) (Fin n) K) * Eu k l = 0 := by
  ext a b
  simp only [Eu, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  split_ifs <;> simp_all

lemma Eu_apply (i j a b : Fin n) : (Eu i j : Matrix (Fin n) (Fin n) K) a b = if i = a ∧ j = b then 1 else 0 := by
  simp [Eu, Matrix.single_apply]

lemma Eu_transpose (i j : Fin n) : (Eu i j : Matrix (Fin n) (Fin n) K)ᵀ = Eu j i := by
  simp [Eu, Matrix.transpose_single]

/-- normal form `s + E_ij`, its inverse -/
lemma n1_inv_psp {i j : Fin n} (hij : i ≠ j) {s : K} (hs : s * s = 1) :
    ((s • 1 + Eu i j : Matrix (Fin n) (Fin n) K) * (s • 1 - Eu i j) = 1) := by
  have h0 : (Eu i j : Matrix (Fin n) (Fin n) K) * Eu i j = 0 := Eu_mul_Eu_ne hij.symm
  simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, h0, smul_smul, hs, one_smul]
  have : s • (s • 1 + Eu i j : Matrix (Fin n) (Fin n) K) = (1 : Matrix (Fin n) (Fin n) K) + s • Eu i j := by
    rw [smul_add, smul_smul, hs, one_smul]
  rw [this]; abel

lemma n1_inv_psp' {i j : Fin n} (hij : i ≠ j) {s : K} (hs : s * s = 1) :
    (((s • 1 + Eu i j : Matrix (Fin n) (Fin n) K))⁻¹) = s • 1 - Eu i j :=
  Matrix.inv_eq_right_inv (n1_inv_psp hij hs)

/-- the move `B₀ = E_jj`, `C₀ = E_ik + E_ki` on `s + E_ij` gives `s + E_ij + E_jk` -/
lemma n1_move {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {s : K} (hs : s * s = 1) :
    (s • 1 + Eu i j : Matrix (Fin n) (Fin n) K) -
      (Eu j j * ((s • 1 + Eu i j : Matrix (Fin n) (Fin n) K)⁻¹)ᵀ - (s • 1 + Eu i j) * Eu j j) *
        (Eu i k + Eu k i) = s • 1 + Eu i j + Eu j k := by
  rw [n1_inv_psp' hij hs, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Eu_transpose]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Eu_mul_Eu_same, Eu_mul_Eu_ne, hij, hij.symm,
    hik, hik.symm, hjk, hjk.symm, ne_eq, not_false_eq_true, smul_zero, add_zero, zero_add, sub_zero]
  abel

/-- the reflection `-1 + 2 E_ii` -/
lemma n2_inv (i : Fin n) :
    (((-1 : K) • 1 + (2 : K) • Eu i i : Matrix (Fin n) (Fin n) K) *
      ((-1 : K) • 1 + (2 : K) • Eu i i)) = 1 := by
  have h0 : (Eu i i : Matrix (Fin n) (Fin n) K) * Eu i i = Eu i i := Eu_mul_Eu_same i i i
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, h0, smul_smul]
  module

lemma n2_move {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ((-1 : K) • 1 + (2 : K) • Eu i i : Matrix (Fin n) (Fin n) K) -
      ((Eu i j + Eu j i) * (((-1 : K) • 1 + (2 : K) • Eu i i : Matrix (Fin n) (Fin n) K)⁻¹)ᵀ -
        ((-1 : K) • 1 + (2 : K) • Eu i i) * (Eu i j + Eu j i)) * (Eu i k + Eu k i) =
      (-1 : K) • 1 + (2 : K) • Eu i i - (2 : K) • Eu j k := by
  rw [Matrix.inv_eq_right_inv (n2_inv i)]
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Eu_transpose]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Eu_mul_Eu_same, Eu_mul_Eu_ne, hij, hij.symm,
    hik, hik.symm, hjk, hjk.symm, ne_eq, not_false_eq_true, smul_zero, add_zero, zero_add, sub_zero]
  module

lemma Eu_eq_vecMulVec (i j : Fin n) :
    (Eu i j : Matrix (Fin n) (Fin n) K) = vecMulVec (Pi.single i 1) (Pi.single j 1) := by
  ext a b
  simp only [Eu_apply, vecMulVec_apply, Pi.single_apply]
  have e1 : (i = a) ↔ (a = i) := eq_comm
  have e2 : (j = b) ↔ (b = j) := eq_comm
  simp only [e1, e2]
  by_cases h1 : a = i <;> by_cases h2 : b = j <;> simp [h1, h2]

/-- adding a multiple of `E_jk` does not change the determinant when `(X⁻¹)_{kj} = 0` -/
lemma det_add_Eu {X : Matrix (Fin n) (Fin n) K} (hX : IsUnit X.det) (j k : Fin n) (c : K)
    (h : X⁻¹ k j = 0) : (X + c • Eu j k).det = X.det := by
  have i1 : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv _ hX
  have e : X + c • Eu j k = X * (1 + vecMulVec (c • (X⁻¹ *ᵥ Pi.single j 1)) (Pi.single k 1)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, i1, Matrix.one_mulVec, Eu_eq_vecMulVec]
    congr 1
    ext a b
    simp [vecMulVec_apply, mul_assoc]
  rw [e, Matrix.det_mul, det_one_add_vecMulVec']
  simp [h]

lemma rank1_c {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : K) :
    ¬ ∃ u v : Fin n → K, vecMulVec u v = a • 1 + Eu i j + Eu j k := by
  rintro ⟨u, v, h⟩
  have e : ∀ x y, u x * v y = (a • 1 + Eu i j + Eu j k : Matrix (Fin n) (Fin n) K) x y := by
    intro x y; rw [← h]; rfl
  have h1 := e i j
  have h2 := e j k
  have h3 := e i k
  have h4 := e j j
  simp [Eu_apply, Matrix.one_apply, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, -mul_eq_zero] at h1 h2 h3 h4
  have : (u i * v j) * (u j * v k) = (u i * v k) * (u j * v j) := by ring
  rw [h1, h2, h3] at this
  simp at this

lemma rank1_a {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a : K} (ha : a ≠ 0) (b c : K) :
    ¬ ∃ u v : Fin n → K, vecMulVec u v = a • 1 + b • Eu i i + c • Eu j k := by
  rintro ⟨u, v, h⟩
  have e : ∀ x y, u x * v y = (a • 1 + b • Eu i i + c • Eu j k : Matrix (Fin n) (Fin n) K) x y := by
    intro x y; rw [← h]; rfl
  have h1 := e j j
  have h2 := e k k
  have h3 := e j k
  have h4 := e k j
  simp [Eu_apply, Matrix.one_apply, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, -mul_eq_zero] at h1 h2 h3 h4
  have : (u j * v j) * (u k * v k) = (u j * v k) * (u k * v j) := by ring
  rw [h1, h2, h3, h4] at this
  simp at this
  exact ha this

lemma rank1_b {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {a b c : K} (hab : a + b ≠ 0)
    (hc : c ≠ 0) :
    ¬ ∃ u v : Fin n → K, vecMulVec u v = a • 1 + b • Eu i i + c • Eu j k := by
  rintro ⟨u, v, h⟩
  have e : ∀ x y, u x * v y = (a • 1 + b • Eu i i + c • Eu j k : Matrix (Fin n) (Fin n) K) x y := by
    intro x y; rw [← h]; rfl
  have h1 := e i i
  have h2 := e j k
  have h3 := e i k
  have h4 := e j i
  simp [Eu_apply, Matrix.one_apply, hij, hik, hjk, hij.symm, hik.symm, hjk.symm, -mul_eq_zero] at h1 h2 h3 h4
  have : (u i * v i) * (u j * v k) = (u i * v k) * (u j * v i) := by ring
  rw [h1, h2, h3, h4] at this
  simp at this
  tauto

end CFSG.LeanEval.Ore
