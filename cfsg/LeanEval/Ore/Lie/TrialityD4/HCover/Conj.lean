module

public import LeanEval.Ore.Lie.TrialityD4.HCover.Defs
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Good triples and their transport

`Good ℓ M n` records `ℓ = M n M⁻¹ n⁻¹` with `M` outer fixed-point-free (i.e. `M ⊗ M^(3) ⊗ M^(9) - 1`
invertible). Frobenius/tensor multiplicativity in characteristic `3` and conjugation of good triples by an
invertible matrix.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.HCover

open Matrix Kronecker

section
variable {R : Type*} [CommRing R]

/-- The data certified by the table: `ℓ = M n M⁻¹ n⁻¹` with `M` an outer fixed-point-free element. -/
def Good (ℓ M n : Matrix (Fin 2) (Fin 2) R) : Prop :=
  M.det = -1 ∧ (n.det = 1 ∨ n.det = -1) ∧ IsUnit (tens M - 1).det ∧ ℓ * n * M = M * n
theorem frobM_map (f : R →+* R) (hf : ∀ x, f x = x ^ 3) (M : Matrix (Fin 2) (Fin 2) R) :
    frobM M = M.map f := by
  ext i j; simp [frobM, hf]

theorem frobM_mul [CharP R 3] (A B : Matrix (Fin 2) (Fin 2) R) :
    frobM (A * B) = frobM A * frobM B := by
  have h : ∀ x : R, frobenius R 3 x = x ^ 3 := fun x => rfl
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [frobM_map (frobenius R 3) h, frobM_map (frobenius R 3) h, frobM_map (frobenius R 3) h,
    Matrix.map_mul]

theorem frobM_one [CharP R 3] : frobM (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [frobM]

theorem tens_mul [CharP R 3] (A B : Matrix (Fin 2) (Fin 2) R) : tens (A * B) = tens A * tens B := by
  unfold tens
  rw [frobM_mul, frobM_mul, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

theorem tens_one [CharP R 3] : tens (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  unfold tens
  rw [frobM_one, frobM_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

/-- Conjugating a good triple by an invertible `P`. -/
theorem Good.conj [CharP R 3] {ℓ M n : Matrix (Fin 2) (Fin 2) R} (h : Good ℓ M n)
    (P : Matrix (Fin 2) (Fin 2) R) (hP : IsUnit P.det) :
    Good (P * ℓ * P⁻¹) (P * M * P⁻¹) (P * n * P⁻¹) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hPP' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_conj ((Matrix.isUnit_iff_isUnit_det P).2 hP), h1]
  · rwa [Matrix.det_conj ((Matrix.isUnit_iff_isUnit_det P).2 hP)]
  · have e1 : tens P * tens P⁻¹ = 1 := by rw [← tens_mul, hPP', tens_one]
    have e2 : tens P⁻¹ * tens P = 1 := by rw [← tens_mul, hPP, tens_one]
    have u1 : IsUnit (tens P).det :=
      IsUnit.of_mul_eq_one (tens P⁻¹).det (by rw [← Matrix.det_mul, e1, Matrix.det_one])
    have u2 : IsUnit (tens P⁻¹).det :=
      IsUnit.of_mul_eq_one (tens P).det (by rw [← Matrix.det_mul, e2, Matrix.det_one])
    have : tens (P * M * P⁻¹) - 1 = tens P * (tens M - 1) * tens P⁻¹ := by
      rw [tens_mul, tens_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, e1]
    rw [this, Matrix.det_mul, Matrix.det_mul]
    exact (u1.mul h3).mul u2
  · calc P * ℓ * P⁻¹ * (P * n * P⁻¹) * (P * M * P⁻¹)
        = P * (ℓ * n * M) * P⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P⁻¹ P, hPP, Matrix.one_mul, ← Matrix.mul_assoc P⁻¹ P, hPP,
            Matrix.one_mul]
      _ = P * M * P⁻¹ * (P * n * P⁻¹) := by
          rw [h4]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc P⁻¹ P, hPP, Matrix.one_mul]

end
end CFSG.LeanEval.Ore.HCover
