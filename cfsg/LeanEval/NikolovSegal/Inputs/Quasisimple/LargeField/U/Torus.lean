module

public import Mathlib
public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.U.RadicalMinus

/-!
# The Levi torus `ℓ(diag(δ,1,…,1))` is a product of four radical elements (node `lfU-torus`)

The rank-one `SU_2 ≅ SL_2(Fix σ)` identity `diag(δ,δ⁻¹) = u(p) l(q) u(r) l(s)`,
`q` any nonzero trace-zero element, `r = (δ⁻¹-1)/q`, `p = -rδ`, `s = -qδ`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.U

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary
open Matrix hiding J

variable {F : Type*} [Field F] {σ : F ≃+* F} {m : ℕ}

/-- The matrix unit `e₀₀`. -/
@[expose] def E00 (F : Type*) [Field F] (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.single 0 0 1

theorem E00_mul : E00 F m * E00 F m = E00 F m := by
  unfold E00
  rw [Matrix.single_mul_single_same]; simp

theorem cj_E00 : cj σ (E00 F m) = E00 F m := by
  ext p q
  simp [cj, E00, Matrix.single_apply, and_comm]

theorem cj_smul_E00 (s : F) (hs : σ s = -s) : cj σ (s • E00 F m) = - (s • E00 F m) := by
  rw [cj_smul, cj_E00, hs, neg_smul]

theorem prod4 (p q r s : F) :
    (fromBlocks 1 (p • E00 F m) 0 1 : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1))
        F) *
      fromBlocks 1 0 (q • E00 F m) 1 * fromBlocks 1 (r • E00 F m) 0 1 * fromBlocks 1 0 (s • E00 F m)
          1 =
    fromBlocks (1 + (p * q + (r * (1 + p * q) + p) * s) • E00 F m) ((r * (1 + p * q) + p) • E00 F m)
      ((q + s + q * r * s) • E00 F m) (1 + (q * r) • E00 F m) := by
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
    zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm, E00_mul,
    smul_smul]
  congr 1 <;> module

theorem det_dU (u : Fˣ) : ((dU u : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det =
    u := by
  rw [dU_coe, det_diagonal]
  unfold dvec
  rw [Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

theorem diag_dvec_eq (x : F) : (diagonal (dvec x) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
    1 + (x - 1) • E00 F m := by
  ext p q
  simp only [Matrix.add_apply, Matrix.smul_apply, E00, Matrix.single_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hpq : p = q
  · subst hpq
    by_cases hp : p = 0
    · subst hp; simp [dvec_zero]
    · simp [dvec_ne _ hp, hp]
      intro h; exact absurd h.symm hp
  · simp [hpq]
    intro h1 h2; exact absurd (h1.symm.trans h2) hpq

theorem torus_prod4 (hσ : IsUnitaryInvolution σ) (δ : F) (hδ : σ δ = δ) (hδ0 : δ ≠ 0) :
    ∃ (p q r s : F) (hp : σ p = -p) (hq : σ q = -q) (hr : σ r = -r) (hs : σ s = -s),
      levi hσ (dU (Units.mk0 δ hδ0)) (by rw [det_dU]; simpa using hδ) =
        uM σ (p • E00 F m) (cj_smul_E00 p hp) * lM σ (q • E00 F m) (cj_smul_E00 q hq) *
          uM σ (r • E00 F m) (cj_smul_E00 r hr) * lM σ (s • E00 F m) (cj_smul_E00 s hs) := by
  obtain ⟨ω, hω0, hω⟩ := hσ.exists_traceZero
  have hσω : σ ω = - ω := by linear_combination hω
  have hδi : σ δ⁻¹ = δ⁻¹ := by rw [map_inv₀, hδ]
  have hr : σ ((δ⁻¹ - 1) / ω) = - ((δ⁻¹ - 1) / ω) := by
    rw [map_div₀, map_sub, hδi, map_one, hσω, div_neg]
  have hp : σ (-((δ⁻¹ - 1) / ω) * δ) = -(-((δ⁻¹ - 1) / ω) * δ) := by
    rw [map_mul, map_neg, hr, hδ]; ring
  have hs : σ (-ω * δ) = -(-ω * δ) := by
    rw [map_mul, map_neg, hσω, hδ]; ring
  refine ⟨-((δ⁻¹ - 1) / ω) * δ, ω, (δ⁻¹ - 1) / ω, -ω * δ, hp, hσω, hr, hs, ?_⟩
  apply UH.ext_mat
  simp only [UH.mat_mul, uM, lM, uPl_mat, lMi_mat]
  rw [prod4]
  have e1 : leviMat σ (dU (Units.mk0 δ hδ0) : GL (Fin (m + 1)) F) =
      fromBlocks (1 + (δ - 1) • E00 F m) 0 0 (1 + (δ⁻¹ - 1) • E00 F m) := by
    have hinv : ((((dU (Units.mk0 δ hδ0) : GL (Fin (m + 1)) F)⁻¹ : GL (Fin (m + 1)) F)) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) = diagonal (dvec (δ⁻¹)) := by
      rw [dU_inv_coe]; rfl
    rw [leviMat, hinv, dU_coe, cj_diagonal, cj_dvec _ hσ.invol, hδi, diag_dvec_eq, diag_dvec_eq]
    rfl
  rw [levi_mat, e1]
  have hA : -((δ⁻¹ - 1) / ω) * δ * ω + ((δ⁻¹ - 1) / ω * (1 + -((δ⁻¹ - 1) / ω) * δ * ω) +
      -((δ⁻¹ - 1) / ω) * δ) * (-ω * δ) = δ - 1 := by
    field_simp
    ring
  have hB : (δ⁻¹ - 1) / ω * (1 + -((δ⁻¹ - 1) / ω) * δ * ω) + -((δ⁻¹ - 1) / ω) * δ = 0 := by
    field_simp
    ring
  have hC : ω + -ω * δ + ω * ((δ⁻¹ - 1) / ω) * (-ω * δ) = 0 := by
    field_simp
    ring
  have hD : ω * ((δ⁻¹ - 1) / ω) = δ⁻¹ - 1 := by field_simp
  rw [hA, hB, hC, hD, zero_smul]

end NikolovSegal.Quasisimple.LargeField.U
