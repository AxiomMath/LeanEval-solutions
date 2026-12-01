module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CS.Core

/-!
# Core lemma, pair construction

`S = t₁₁ uuᵀ + t₁₂ (uvᵀ + vuᵀ) + t₂₂ vvᵀ` gives `S M = Nmat w₁ w₂ (Mu) (Mv)`.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem sym_dot {M : Matrix (Fin n) (Fin n) K} (hM : Mᵀ = M) (u v : Fin n → K) :
    (M *ᵥ u) ⬝ᵥ v = (M *ᵥ v) ⬝ᵥ u := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]

theorem vecMulVec_mul_sym {M : Matrix (Fin n) (Fin n) K} (hM : Mᵀ = M) (x y : Fin n → K) :
    vecMulVec x y * M = vecMulVec x (M *ᵥ y) := by
  have hs : ∀ j k, M k j = M j k := fun j k => by simpa using congrFun (congrFun hM j) k
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hs j k]; ring

theorem transpose_vecMulVec' (x y : Fin n → K) : (vecMulVec x y)ᵀ = vecMulVec y x := by
  ext i j; simp [vecMulVec_apply, mul_comm]

/-- the symmetric matrix built from `u, v` and a symmetric `T` -/
@[expose] def Spair (u v : Fin n → K) (t₁₁ t₁₂ t₂₂ : K) : Matrix (Fin n) (Fin n) K :=
  t₁₁ • vecMulVec u u + t₁₂ • (vecMulVec u v + vecMulVec v u) + t₂₂ • vecMulVec v v

theorem Spair_symm (u v : Fin n → K) (t₁₁ t₁₂ t₂₂ : K) : (Spair u v t₁₁ t₁₂ t₂₂)ᵀ = Spair u v t₁₁ t₁₂ t₂₂ := by
  simp only [Spair, Matrix.transpose_add, Matrix.transpose_smul, transpose_vecMulVec']
  rw [add_comm (vecMulVec v u) (vecMulVec u v)]

theorem Spair_mul {M : Matrix (Fin n) (Fin n) K} (hM : Mᵀ = M) (u v : Fin n → K)
    (t₁₁ t₁₂ t₂₂ : K) :
    Spair u v t₁₁ t₁₂ t₂₂ * M =
      Nmat (t₁₁ • u + t₁₂ • v) (t₁₂ • u + t₂₂ • v) (M *ᵥ u) (M *ᵥ v) := by
  simp only [Spair, Matrix.add_mul, Matrix.smul_mul, vecMulVec_mul_sym hM]
  ext i j
  simp only [Nmat, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem pair_core (hn : 3 ≤ n) {M : Matrix (Fin n) (Fin n) K} (hM : Mᵀ = M) {u v : Fin n → K}
    (hu : Ind2 u v) (hMuv : Ind2 (M *ᵥ u) (M *ᵥ v)) (t₁₁ t₁₂ t₂₂ p r s : K)
    (hp : (M *ᵥ u) ⬝ᵥ u = p) (hr : (M *ᵥ u) ⬝ᵥ v = r) (hs : (M *ᵥ v) ⬝ᵥ v = s)
    (hΔ : t₁₁ * t₂₂ - t₁₂ ^ 2 ≠ 0)
    (hdet : (1 + (t₁₁ * p + t₁₂ * r)) * (1 + (t₁₂ * r + t₂₂ * s)) -
      (t₁₂ * p + t₂₂ * r) * (t₁₁ * r + t₁₂ * s) = 1)
    (hH : ¬ (t₁₁ * p + t₁₂ * r = 1 ∧ t₁₂ * p + t₂₂ * r = 0 ∧ t₁₁ * r + t₁₂ * s = 0 ∧
      t₁₂ * r + t₂₂ * s = 1)) :
    ∃ S : Matrix (Fin n) (Fin n) K, Sᵀ = S ∧ (1 + S * M).det = 1 ∧
      SiegelServable n K (1 + S * M) := by
  have hr' : (M *ᵥ v) ⬝ᵥ u = r := by rw [← sym_dot hM, hr]
  have hW : Ind2 (t₁₁ • u + t₁₂ • v) (t₁₂ • u + t₂₂ • v) := by
    obtain ⟨P, Q, hm⟩ := hu
    refine ⟨P, Q, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    intro h0
    apply hm
    have : (t₁₁ * t₂₂ - t₁₂ ^ 2) * (u P * v Q - u Q * v P) = 0 := by linear_combination h0
    exact (mul_eq_zero.1 this).resolve_left hΔ
  refine ⟨Spair u v t₁₁ t₁₂ t₂₂, Spair_symm _ _ _ _ _, ?_⟩
  rw [Spair_mul hM]
  have e11 : (M *ᵥ u) ⬝ᵥ (t₁₁ • u + t₁₂ • v) = t₁₁ * p + t₁₂ * r := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hp, hr]; rfl
  have e12 : (M *ᵥ u) ⬝ᵥ (t₁₂ • u + t₂₂ • v) = t₁₂ * p + t₂₂ * r := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hp, hr]; rfl
  have e21 : (M *ᵥ v) ⬝ᵥ (t₁₁ • u + t₁₂ • v) = t₁₁ * r + t₁₂ * s := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hr', hs]; rfl
  have e22 : (M *ᵥ v) ⬝ᵥ (t₁₂ • u + t₂₂ • v) = t₁₂ * r + t₂₂ * s := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hr', hs]; rfl
  constructor
  · rw [det_one_add_N, e11, e12, e21, e22]; exact hdet
  · apply servable_of_N hn hW hMuv
    rw [e11, e12, e21, e22]; exact hH

theorem pair_ok (hn : 3 ≤ n) {M : Matrix (Fin n) (Fin n) K} (hM : Mᵀ = M) {u v : Fin n → K}
    (hu : Ind2 u v) (hMuv : Ind2 (M *ᵥ u) (M *ᵥ v)) (p r s : K)
    (hp : (M *ᵥ u) ⬝ᵥ u = p) (hr : (M *ᵥ u) ⬝ᵥ v = r) (hs : (M *ᵥ v) ⬝ᵥ v = s)
    (hex : ¬ (p = 0 ∧ s = 0 ∧ r ≠ 0 ∧ (2 : K) = 0)) :
    ∃ S : Matrix (Fin n) (Fin n) K, Sᵀ = S ∧ (1 + S * M).det = 1 ∧
      SiegelServable n K (1 + S * M) := by
  by_cases hp0 : p = 0
  · by_cases hs0 : s = 0
    · by_cases hr0 : r = 0
      · refine pair_core hn hM hu hMuv 1 0 1 p r s hp hr hs (by norm_num) ?_ ?_
        · subst hp0; subst hs0; subst hr0; norm_num
        · subst hp0; subst hs0; subst hr0; norm_num
      · have h2 : (2 : K) ≠ 0 := fun h => hex ⟨hp0, hs0, hr0, h⟩
        refine pair_core hn hM hu hMuv 1 1 (1 + 2 / r) p r s hp hr hs ?_ ?_ ?_
        · field_simp; ring_nf; simpa using ⟨hr0, h2⟩
        · subst hp0; subst hs0; field_simp; ring
        · subst hp0; subst hs0
          rintro ⟨-, -, h3, -⟩
          simp at h3
          exact hr0 h3
    · refine pair_core hn hM hu hMuv 0 1 ((p * s - r ^ 2 - 2 * r) / s) p r s hp hr hs
        (by simp) ?_ ?_
      · subst hp0; field_simp; ring
      · rintro ⟨-, -, h3, -⟩
        apply hs0
        simpa using h3
  · refine pair_core hn hM hu hMuv ((p * s - r ^ 2 - 2 * r) / p) 1 0 p r s hp hr hs (by simp) ?_ ?_
    · field_simp; ring
    · rintro ⟨-, h2, -, -⟩
      apply hp0
      simpa using h2

end CFSG.LeanEval.Ore
