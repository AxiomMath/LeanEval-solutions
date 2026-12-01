module

-- Copied from the Ore team (`leaneval/ore_conjecture`, Lie/PSL/Sourour.lean) with the namespace
-- changed.

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SourourStep
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Width.Sourour

Block-matrix determinant and product identities used in Sourour's theorem on products of
two commutators-of-unipotents (every non-scalar matrix is a product of two matrices with prescribed
spectral shape), assembled from `SourourStep`.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix

variable {K : Type*} [Field K]

theorem det_blk_upper {m : ℕ} (a : K) (r : Fin m → K) (S : Matrix (Fin m) (Fin m) K) :
    (blk a r 0 S).det = a * S.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have : ∀ i : Fin m, (-1 : K) ^ (i.succ : ℕ) * blk a r 0 S i.succ 0 *
      ((blk a r 0 S).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    intro i; simp
  simp only [this, Finset.sum_const_zero, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, blk_zero_zero]
  congr 2

theorem det_blk {m : ℕ} (a : K) (ha : a ≠ 0) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K) :
    (blk a r c D).det = a * (D - a⁻¹ • vecMulVec c r).det := by
  have h1 : blk a r c D = blk 1 0 (a⁻¹ • c) 1 * blk a r 0 (D - a⁻¹ • vecMulVec c r) := by
    rw [blk_mul]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · show a = 1 * a + (0 : Fin m → K) ⬝ᵥ 0
      simp
    · show r j = 1 * r j + ((0 : Fin m → K) ᵥ* (D - a⁻¹ • vecMulVec c r)) j
      simp
    · show c i = a⁻¹ • c i * a + (1 *ᵥ (0 : Fin m → K)) i
      simp
      field_simp
    · show D i j = a⁻¹ • c i * r j + ((1 : Matrix (Fin m) (Fin m) K) *
        (D - a⁻¹ • vecMulVec c r)) i j
      simp [vecMulVec_apply]
      ring
  have h2 : (blk (1 : K) 0 (a⁻¹ • c) 1).det = 1 := by
    have hL : (blk (1 : K) 0 (a⁻¹ • c) 1).IsLowerTriangular :=
      blk_isLower _ _ _ (fun i j h => Matrix.one_apply_ne (ne_of_lt h))
    rw [det_of_lowerTriangular _ hL]
    simp [Fin.prod_univ_succ]
  rw [h1, det_mul, h2, one_mul, det_blk_upper]


theorem blk_congr {m : ℕ} {a a' : K} {r r' c c' : Fin m → K} {D D' : Matrix (Fin m) (Fin m) K}
    (ha : a = a') (hr : r = r') (hc : c = c') (hD : D = D') : blk a r c D = blk a' r' c' D' := by
  subst ha hr hc hD; rfl

theorem blk_diag_mul {m : ℕ} (Q Q' : Matrix (Fin m) (Fin m) K) :
    blk (1 : K) 0 0 Q * blk (1 : K) 0 0 Q' = blk 1 0 0 (Q * Q') := by
  rw [blk_mul]
  refine blk_congr (by simp) (by funext j; simp) (by funext i; simp) (by ext i j; simp)

theorem vecMulVec_mul' {m : ℕ} (c r : Fin m → K) (Q : Matrix (Fin m) (Fin m) K) :
    vecMulVec c r * Q = vecMulVec c (r ᵥ* Q) := by
  ext i j
  simp [vecMulVec_apply, Matrix.mul_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc]

theorem mul_vecMulVec' {m : ℕ} (c r : Fin m → K) (Q : Matrix (Fin m) (Fin m) K) :
    Q * vecMulVec c r = vecMulVec (Q *ᵥ c) r := by
  ext i j
  simp [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem det_units_conj' {n : Type*} [Fintype n] [DecidableEq n] (B : (Matrix n n K)ˣ)
    (M : Matrix n n K) : ((B : Matrix n n K) * M * (↑B⁻¹ : Matrix n n K)).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul]
  simp

theorem sourour : ∀ (m : ℕ) (A : Matrix (Fin (m+1)) (Fin (m+1)) K) (β γ : Fin (m+1) → K),
    (∀ i, β i ≠ 0) → (∀ i, γ i ≠ 0) → (m = 0 ∨ ∀ c : K, A ≠ c • 1) →
    ∏ i, β i * γ i = A.det →
    ∃ (P : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) (L U : Matrix (Fin (m+1)) (Fin (m+1)) K),
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ (∀ i, L i i = β i) ∧ (∀ i, U i i = γ i) ∧
      A = P * (L * U) * P⁻¹ := by
  intro m
  induction m with
  | zero =>
    intro A β γ hβ hγ _ hdet
    refine ⟨1, diagonal β, diagonal γ, ?_, ?_, by simp, by simp, ?_⟩
    · intro i j h; exact diagonal_apply_ne _ (ne_of_lt h)
    · intro i j h; exact diagonal_apply_ne _ (ne_of_gt h)
    · have h1 : A.det = A 0 0 := Matrix.det_fin_one A
      have h2 : ∏ i : Fin (0+1), β i * γ i = β 0 * γ 0 := Fin.prod_univ_one _
      rw [h1, h2] at hdet
      ext i j
      have hi : i = 0 := Fin.ext (by have := i.2; omega)
      have hj : j = 0 := Fin.ext (by have := j.2; omega)
      subst hi hj
      simp [← hdet]
  | succ m ih =>
    intro A β γ hβ hγ hns hdet
    have hne : A.det ≠ 0 := by
      rw [← hdet]; exact Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hβ i) (hγ i)
    have hns' : ∀ c : K, A ≠ c • 1 := hns.resolve_left (Nat.succ_ne_zero m)
    have ha : β 0 * γ 0 ≠ 0 := mul_ne_zero (hβ 0) (hγ 0)
    obtain ⟨B, r, c, D, hA, hS⟩ := sourour_step (m := m+1) (Nat.succ_pos m) A hne hns' ha
    set a := β 0 * γ 0 with hadef
    have hdetS : (D - a⁻¹ • vecMulVec c r).det = ∏ i : Fin (m+1), β i.succ * γ i.succ := by
      have h1 : A.det = a * (D - a⁻¹ • vecMulVec c r).det := by
        rw [hA, det_units_conj', det_blk a ha]
      rw [Fin.prod_univ_succ] at hdet
      rw [h1] at hdet
      exact (mul_left_cancel₀ ha hdet).symm
    obtain ⟨Q, L', U', hL', hU', hLd, hUd, hQ⟩ := ih (D - a⁻¹ • vecMulVec c r)
      (fun i => β i.succ) (fun i => γ i.succ) (fun i => hβ _) (fun i => hγ _)
      (hS.imp_left (fun h => by omega)) hdetS.symm
    set S := D - a⁻¹ • vecMulVec c r with hSdef
    set Qm : Matrix (Fin (m+1)) (Fin (m+1)) K := (Q : Matrix (Fin (m+1)) (Fin (m+1)) K) with hQm
    set Qi : Matrix (Fin (m+1)) (Fin (m+1)) K := ((Q⁻¹ : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) :
      Matrix (Fin (m+1)) (Fin (m+1)) K) with hQi
    have hQQi : Qm * Qi = 1 := Units.mul_inv Q
    have hQiQ : Qi * Qm = 1 := Units.inv_mul Q
    have hb : β 0 ≠ 0 := hβ 0
    have hg : γ 0 ≠ 0 := hγ 0
    set l : Fin (m+1) → K := fun i => (γ 0)⁻¹ * (Qi *ᵥ c) i with hl
    set u : Fin (m+1) → K := fun j => (β 0)⁻¹ * (r ᵥ* Qm) j with hu
    let Qt : (Matrix (Fin (m+2)) (Fin (m+2)) K)ˣ :=
      ⟨blk 1 0 0 Qm, blk 1 0 0 Qi, by rw [blk_diag_mul, hQQi, blk_one],
        by rw [blk_diag_mul, hQiQ, blk_one]⟩
    have hkey : blk a r c D * blk 1 0 0 Qm = blk 1 0 0 Qm * (blk (β 0) 0 l L' * blk (γ 0) u 0 U') :=
      by
      rw [blk_mul a r c D, blk_mul (β 0) 0 l L']
      refine Eq.trans ?_ (blk_mul (1 : K) (0 : Fin (m+1) → K) 0 Qm _ _ _ _).symm
      refine blk_congr (by simp [hadef]) ?_ ?_ ?_
      · funext j
        simp [hu, Matrix.vecMul, dotProduct, hb]
      · funext i
        have hv : (fun i => l i * γ 0 + (L' *ᵥ (0 : Fin (m+1) → K)) i) = Qi *ᵥ c := by
          funext i; simp [hl, hg]; field_simp
        simp only [hv]
        simp [Matrix.mulVec_mulVec, hQQi]
      · have hQl : Qm *ᵥ l = (γ 0)⁻¹ • c := by
          have : l = (γ 0)⁻¹ • (Qi *ᵥ c) := rfl
          rw [this, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hQQi, Matrix.one_mulVec]
        have h1 : Qm * (L' * U') = S * Qm := by
          rw [hQ]; simp only [mul_assoc, hQiQ, mul_one]
        have h2 : Qm * vecMulVec l u = a⁻¹ • vecMulVec c (r ᵥ* Qm) := by
          rw [mul_vecMulVec', hQl]
          ext i j
          simp [vecMulVec_apply, hu, hadef, mul_comm, mul_left_comm, mul_assoc]
        have hD : D = S + a⁻¹ • vecMulVec c r := by simp [hSdef]
        have E : D * Qm = Qm * (vecMulVec l u + L' * U') := by
          rw [Matrix.mul_add, h1, h2, hD, Matrix.add_mul, Matrix.smul_mul, vecMulVec_mul']
          exact add_comm _ _
        funext i j
        simp only [Pi.zero_apply, mul_zero, zero_mul, zero_add]
        exact congr_fun (congr_fun E i) j
    refine ⟨B * Qt, blk (β 0) 0 l L', blk (γ 0) u 0 U', blk_isLower _ _ _ hL',
      blk_isUpper _ _ _ hU', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · exact hLd i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · exact hUd i
    · have hkey' : blk a r c D * (Qt : Matrix (Fin (m+2)) (Fin (m+2)) K) =
          (Qt : Matrix (Fin (m+2)) (Fin (m+2)) K) * (blk (β 0) 0 l L' * blk (γ 0) u 0 U') := hkey
      have h2 : blk a r c D = (Qt : Matrix (Fin (m+2)) (Fin (m+2)) K) *
          (blk (β 0) 0 l L' * blk (γ 0) u 0 U') * (↑Qt⁻¹ : Matrix (Fin (m+2)) (Fin (m+2)) K) := by
        rw [← hkey', mul_assoc, Units.mul_inv, mul_one]
      rw [hA, h2]
      simp [mul_assoc]

end NikolovSegal.Quasisimple.Width
