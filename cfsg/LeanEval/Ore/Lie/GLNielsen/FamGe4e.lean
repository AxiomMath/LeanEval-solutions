module

public import LeanEval.Ore.Lie.GLNielsen.FamGe4d
public import LeanEval.Ore.Lie.GLNielsen.Sourour3

/-!
# P3c, `m = 3`: `glData_three_ge4` (GL data for `3 × 3` blocks, `q ≥ 4`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.GLNielsen

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

/-- the det-fix for `f = (X - α) r` with `α`, `r` coprime -/
theorem detFix_linear {m : ℕ} {a : Matrix (Fin m) (Fin m) K} {f r : K[X]} {α : K} (hc : IsCyc a f)
    (hf : f = (X - C α) * r) (hcop : IsCoprime (X - C α) r) :
    ∀ t : Kˣ, ∃ Z : Matrix (Fin m) (Fin m) K, Commute Z a ∧ IsUnit Z.det ∧
      σ (t * Z.det) = t * Z.det := by
  refine detFix_of_split hc hf hcop (by rw [natDegree_X_sub_C]) fun t => ⟨t⁻¹, ?_⟩
  rw [natDegree_X_sub_C, pow_one, Units.mul_inv, map_one]

theorem glDataStd_three_ge4 {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 4 ≤ q) (l : GL (Fin 3) K)
    (hdet : (l : Matrix (Fin 3) (Fin 3) K).det = σ (l : Matrix (Fin 3) (Fin 3) K).det)
    (hnc : ∀ a : K, (l : Matrix (Fin 3) (Fin 3) K) ≠ a • 1) :
    GLDataStd σ 3 (l : Matrix (Fin 3) (Fin 3) K) := by
  classical
  have hlu : IsUnit (l : Matrix (Fin 3) (Fin 3) K).det := (Matrix.isUnit_iff_isUnit_det _).1 l.isUnit
  obtain ⟨α, β, hnf, hβ0, hβ, hβ1, hβm1, hN, hNδ⟩ :=
    exists_alpha_beta hσq hK hq (δ := (l : Matrix (Fin 3) (Fin 3) K).det) hdet.symm hlu.ne_zero
  have hββ : β * β ≠ 1 := by
    intro h
    have h2 : (β - 1) * (β + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hβ1 (sub_eq_zero.1 h3)
    · exact hβm1 (eq_neg_of_add_eq_zero_left h3)
  have hα0 : α ≠ 0 := fun h => hnf (by rw [h, map_zero])
  have hσα0 : σ α ≠ 0 := fun h => hα0 (by rw [← hσ α, h, map_zero])
  have hnf' : σ (σ α) ≠ σ α := by rw [hσ]; exact fun h => hnf h.symm
  have hαβ : α ≠ β := fun h => hnf (by rw [h, hβ])
  have hσαβ : σ α ≠ β := fun h => hnf' (by rw [h, hβ])
  have hασ : α ≠ σ α := fun h => hnf h.symm
  have hβi : σ β⁻¹ = β⁻¹ := by rw [map_inv₀, hβ]
  have hβi0 : β⁻¹ ≠ 0 := inv_ne_zero hβ0
  have hαi0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have hσαi0 : (σ α)⁻¹ ≠ 0 := inv_ne_zero hσα0
  have h0 : ∀ x y z : K, ((X - C x) * (X - C y) * (X - C z) : K[X]).coeff 0 = -(x * y * z) := by
    intro x y z; simp [Polynomial.mul_coeff_zero]
  have hf0 : (pat3Poly α (σ α) β 1).coeff 0 = α * σ α * (-β) ^ 1 := pat3Poly_coeff_zero _ _ _ 1
  have hfσ : σ (α * σ α * (-β) ^ 1) = α * σ α * (-β) ^ 1 := by
    rw [map_mul, map_mul, map_pow, map_neg, hβ, hσ, mul_comm α]
  have hUf : UReg σ (pat3Poly α (σ α) β 1) :=
    ureg_pat3 1 hα0 hσα0 hβ0 hβ (pairs_f hσ hnf hβ hβ0 hββ hN)
  have hfeq : pat3Poly α (σ α) β 1 = (X - C α) * ((X - C (σ α)) * (X - C β)) := by
    simp only [pat3Poly, pow_one]; ring
  have hfexp : pat3Poly α (σ α) β 1 = (X - C α) * (X - C (σ α)) * (X - C β) := by
    simp [pat3Poly]
  have hcopα : IsCoprime (X - C α) ((X - C (σ α)) * (X - C β)) :=
    IsCoprime.mul_right (cop_lin hασ) (cop_lin hαβ)
  by_cases hδ1 : (l : Matrix (Fin 3) (Fin 3) K).det = 1
  · have hgexp : pat3Poly α⁻¹ (σ α)⁻¹ β⁻¹ 1 = (X - C α⁻¹) * (X - C (σ α)⁻¹) * (X - C β⁻¹) := by
      simp [pat3Poly]
    obtain ⟨B, E, hBE, hB, hE⟩ := s3_ge4 hασ hαβ hσαβ
      (fun h => hασ (inv_injective h)) (fun h => hαβ (inv_injective h))
      (fun h => hσαβ (inv_injective h)) hα0 hσα0 hβ0 hαi0 hσαi0 hβi0 hfexp hgexp
      (l : Matrix (Fin 3) (Fin 3) K) hnc (by
        rw [hδ1, pat3Poly_coeff_zero, pat3Poly_coeff_zero]
        field_simp)
    have hBu : IsUnit B.det := by
      have := hlu; rw [hBE, Matrix.det_mul] at this
      exact isUnit_of_mul_isUnit_left this
    refine Or.inl ⟨B, pat3Poly α (σ α) β 1, hBu, hB, ?_, hUf, by rw [hf0]; exact hfσ,
      detFix_linear hB hfeq hcopα⟩
    have hBinv : B⁻¹ * (l : Matrix (Fin 3) (Fin 3) K) = E := by
      rw [hBE, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]
    rw [hBinv, frev_pat3 hα0 hσα0 hβ0 1]
    exact hE
  · have hNd : α * σ α = (l : Matrix (Fin 3) (Fin 3) K).det := hNδ hδ1
    have hσαβi : σ α ≠ β⁻¹ := fun h => hnf (by
      have := congrArg σ h
      rw [hσ, hβi] at this
      exact h.trans this.symm)
    have hσσα : σ α ≠ (σ α)⁻¹ := fun h => sq_ne_one_of_nf hσ hnf' (by
      have := mul_inv_cancel₀ hσα0
      rwa [← h] at this)
    have hgexp : pat3Poly (σ α) (σ α)⁻¹ β⁻¹ 1 =
        (X - C (σ α)) * (X - C (σ α)⁻¹) * (X - C β⁻¹) := by simp [pat3Poly]
    obtain ⟨B, E, hBE, hB, hE⟩ := s3_ge4 hασ hαβ hσαβ hσσα hσαβi
      (fun h => hσαβ (inv_injective h)) hα0 hσα0 hβ0 hσα0 hσαi0 hβi0 hfexp hgexp
      (l : Matrix (Fin 3) (Fin 3) K) hnc (by
        rw [← hNd, pat3Poly_coeff_zero, pat3Poly_coeff_zero]
        field_simp)
    have hBu : IsUnit B.det := by
      have := hlu; rw [hBE, Matrix.det_mul] at this
      exact isUnit_of_mul_isUnit_left this
    have hBinv : B⁻¹ * (l : Matrix (Fin 3) (Fin 3) K) = E := by
      rw [hBE, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBu, Matrix.one_mul]
    have hgfr : (X - C (σ α)) * frev ((X - C (σ α)) * (X - C β)) =
        pat3Poly (σ α) (σ α)⁻¹ β⁻¹ 1 := by
      rw [frev_mul', frev_X_sub_C_fg4 hσα0, frev_X_sub_C_fg4 hβ0]
      simp only [pat3Poly, pow_one]; ring
    refine Or.inr ⟨B, α, (X - C (σ α)) * (X - C β), hBu, by rw [← hfeq]; exact hB, ?_, ?_,
      by rw [← hfeq]; exact hUf, ?_, by rw [← hfeq, hf0]; exact hfσ⟩
    · simp only [eval_mul, eval_sub, eval_X, eval_C]
      exact mul_ne_zero (sub_ne_zero.2 hασ) (sub_ne_zero.2 hαβ)
    · rw [hBinv, hgfr]; exact hE
    · rw [hgfr]
      exact ureg_pat3 1 hσα0 hσαi0 hβi0 hβi (pairs_g hσ hnf hβ hβ0 hββ hN)

/-- **P3c, `m = 3`.** -/
theorem glData_three_ge4 {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 4 ≤ q) (l : GL (Fin 3) K)
    (hdet : (l : Matrix (Fin 3) (Fin 3) K).det = σ (l : Matrix (Fin 3) (Fin 3) K).det)
    (hnc : ∀ a : K, (l : Matrix (Fin 3) (Fin 3) K) ≠ a • 1) :
    GLData σ 3 (l : Matrix (Fin 3) (Fin 3) K) :=
  Or.inl (glDataStd_three_ge4 hσq hσ hK hq l hdet hnc)

end CFSG.LeanEval.Ore.SUn.Cell
