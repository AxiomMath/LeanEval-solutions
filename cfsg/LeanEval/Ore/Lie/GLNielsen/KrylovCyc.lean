module

public import LeanEval.Ore.Lie.GLCore.Bridge
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Cyclicity from a Krylov-type recurrence

If `E κ_t = κ_{t+1} + ρ_t κ_0` for `t < n`, `κ_n = 0` and `κ_0, …, κ_{n-1}` are linearly independent
(`n = card ι`), then `E` is cyclic with characteristic polynomial `X^n - ∑ ρ_t X^{n-1-t}`.
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the monic polynomial `X^n - ∑ ρ_t X^{n-1-t}` -/
@[expose] noncomputable def recPoly (n : ℕ) (ρ : ℕ → K) : K[X] :=
  X ^ n - ∑ t ∈ Finset.range n, C (ρ t) * X ^ (n - 1 - t)

theorem krylov_eq (E : Matrix ι ι K) (κ : ℕ → ι → K) (ρ : ℕ → K) (n : ℕ)
    (hrec : ∀ t, t < n → E *ᵥ κ t = κ (t + 1) + ρ t • κ 0) :
    ∀ j, j ≤ n → κ j = (E ^ j) *ᵥ κ 0 - ∑ t ∈ Finset.range j, ρ t • ((E ^ (j - 1 - t)) *ᵥ κ 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : j < n := by omega
    have h1 : κ (j + 1) = E *ᵥ κ j - ρ j • κ 0 := by
      rw [hrec j hj']; abel
    rw [h1, ih (by omega), Matrix.mulVec_sub, Matrix.mulVec_sum, Finset.sum_range_succ]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, Matrix.one_mulVec]
    have : ∑ x ∈ Finset.range j, ρ x • (E ^ (j - 1 - x + 1)) *ᵥ κ 0
        = ∑ x ∈ Finset.range j, ρ x • (E ^ (j - x)) *ᵥ κ 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Finset.mem_range.1 hx
      congr 3; omega
    rw [this]; abel


theorem aeval_recPoly (E : Matrix ι ι K) (n : ℕ) (ρ : ℕ → K) :
    aeval E (recPoly n ρ) = E ^ n - ∑ t ∈ Finset.range n, ρ t • E ^ (n - 1 - t) := by
  unfold recPoly
  rw [map_sub, map_pow, aeval_X, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem recPoly_monic (n : ℕ) (hn : 0 < n) (ρ : ℕ → K) : (recPoly n ρ).Monic := by
  unfold recPoly
  apply Polynomial.monic_X_pow_sub
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Finset.sup_lt_iff (by exact WithBot.bot_lt_coe _)]
  intro t ht
  refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
  have := Finset.mem_range.1 ht
  exact_mod_cast (by omega : n - 1 - t < n)

theorem recPoly_natDegree (n : ℕ) (hn : 0 < n) (ρ : ℕ → K) : (recPoly n ρ).natDegree = n := by
  unfold recPoly
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := n - 1) ?_) ?_
    · intro t ht
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · simpa using hn

end CFSG.LeanEval.Ore.GLNielsen
