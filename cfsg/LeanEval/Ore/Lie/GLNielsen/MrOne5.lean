module

public import LeanEval.Ore.Lie.GLNielsen.MrOne4

/-!
# N5 `mr_one`, part 5: the conjugation step and the block (coprime) case
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Polynomial Matrix CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K]

/-- two `c`-transvections are conjugate, so a cyclic factorisation of one gives one of the other -/
theorem finish_conj {ι : Type*} [Fintype ι] [DecidableEq ι] {M B E : Matrix ι ι K} {f g : K[X]}
    {c : K} {a φ u φ' : ι → K} (ha : a ≠ 0) (hφ : φ ≠ 0) (hφa : φ ⬝ᵥ a = 0)
    (hu : u ≠ 0) (hφ' : φ' ≠ 0) (hφ'u : φ' ⬝ᵥ u = 0)
    (hM : M = c • 1 + vecMulVec a φ) (hB : IsCyc B f) (hE : IsCyc E g)
    (hBE : B * E = c • 1 + vecMulVec u φ') :
    ∃ B' E' : Matrix ι ι K, M = B' * E' ∧ IsCyc B' f ∧ IsCyc E' g := by
  obtain ⟨P, Pi, h1, h2, hPa, hPφ⟩ := exists_conj_pair a φ u φ' ha hφ hu hφ' hφa hφ'u
  have hφPi : φ ᵥ* Pi = φ' := by
    rw [← hPφ, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  have hPM : P * M * Pi = B * E := by
    rw [hBE, hM, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      h1, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hPa, hφPi]
  have hMe : M = Pi * (B * E) * P := by
    rw [← hPM]
    calc M = (Pi * P) * M * (Pi * P) := by rw [h2, Matrix.one_mul, Matrix.mul_one]
      _ = Pi * (P * M * Pi) * P := by simp only [Matrix.mul_assoc]
  refine ⟨Pi * B * P, Pi * E * P, ?_, isCyc_conjM Pi P h2 h1 hB, isCyc_conjM Pi P h2 h1 hE⟩
  have : Pi * B * P * (Pi * E * P) = Pi * B * (P * Pi) * E * P := by simp only [Matrix.mul_assoc]
  rw [this, h1, Matrix.mul_one, hMe]
  simp only [Matrix.mul_assoc]

end CFSG.LeanEval.Ore.GLNielsen
