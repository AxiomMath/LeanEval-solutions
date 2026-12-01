module

public import LeanEval.Ore.Lie.GLNielsen.ETune1

/-!
# Powers of the perturbed nilpotent (rank one perturbation with `e_m^T N0^c ζ = 0`)
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pert_mulVec (N0 : Matrix ι ι K) (z φ w : ι → K) :
    (N0 + vecMulVec z φ) *ᵥ w = N0 *ᵥ w + (φ ⬝ᵥ w) • z := by
  rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]

theorem pert_pow (N0 : Matrix ι ι K) (z φ : ι → K) (hz : ∀ c : ℕ, φ ⬝ᵥ ((N0 ^ c) *ᵥ z) = 0)
    (v : ι → K) : ∀ t : ℕ, ((N0 + vecMulVec z φ) ^ t) *ᵥ v =
      (N0 ^ t) *ᵥ v + ∑ b ∈ Finset.range t, (φ ⬝ᵥ ((N0 ^ b) *ᵥ v)) • ((N0 ^ (t - 1 - b)) *ᵥ z) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_sum,
      pert_mulVec]
    have h1 : ∀ b ∈ Finset.range t, (N0 + vecMulVec z φ) *ᵥ ((φ ⬝ᵥ ((N0 ^ b) *ᵥ v)) •
        ((N0 ^ (t - 1 - b)) *ᵥ z)) = (φ ⬝ᵥ ((N0 ^ b) *ᵥ v)) • ((N0 ^ (t + 1 - 1 - b)) *ᵥ z) := by
      intro b hb
      have hb' := Finset.mem_range.1 hb
      rw [Matrix.mulVec_smul, pert_mulVec, hz, zero_smul, add_zero, Matrix.mulVec_mulVec,
        ← pow_succ']
      congr 3; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_range_succ, pow_succ']
    simp only [Matrix.mulVec_mulVec, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    abel

end CFSG.LeanEval.Ore.GLNielsen
