module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegAux

/-!
# `repair_C_neg` for `n ≥ 4` (q = 3, `A + 1 = u vᵀ`)
* `n` even: `ε = -1`, `A' = -A`, no move.
* `n` odd: `ε = -1`, `B₀ = t w wᵀ` with `wᵀ C w ≠ 0`, `w ∉ ⟨u⟩`.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

lemma vmv_mulVec (u v a : Fin n → K) : vecMulVec u v *ᵥ a = (v ⬝ᵥ a) • u := by
  ext i
  simp [Matrix.mulVec, vecMulVec_apply, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_comm,
    mul_left_comm]

theorem neg_even [Finite K] (hn4 : 4 ≤ n) (he : Even n) (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (k0 : StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B)
    (hq : Nat.card K = 3) (hdet : (A : Matrix (Fin n) (Fin n) K).det = 1)
    (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (u v : Fin n → K) (huv : vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) + 1) :
    SiegelCell n K g := by
  obtain ⟨h3z, h2ne⟩ := three_zero_two_ne hq
  refine cell_up_mat g hg k0 C B A hform 0 (by simp) (-1) (Or.inr rfl)
    (-(A : Matrix (Fin n) (Fin n) K)) ?_ ?_ (by simp)
  · simp [Matrix.det_neg, hdet, he.neg_one_pow]
  · refine ⟨?_, ?_, ?_⟩
    · intro c hc
      apply hA (-c)
      have := congrArg Neg.neg hc
      simpa [neg_smul] using this
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · omega
      · omega
    · rintro - ⟨u', v', h⟩
      obtain ⟨a, ha0, ha⟩ := exists_common_ker (m := 2) (by omega) ![v, v']
      have e : vecMulVec u v + vecMulVec u' v' = (2 : K) • (1 : Matrix (Fin n) (Fin n) K) := by
        rw [huv, h]
        ext i j
        simp [Matrix.one_apply]
        split_ifs <;> ring
      have h1 : (vecMulVec u v + vecMulVec u' v') *ᵥ a = 0 := by
        rw [Matrix.add_mulVec, vmv_mulVec, vmv_mulVec]
        have e1 := ha 0
        have e2 := ha 1
        simp at e1 e2
        simp [e1, e2]
      rw [e, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      rcases smul_eq_zero.1 h1 with h1 | h1
      · exact h2ne h1
      · exact ha0 h1

end CFSG.LeanEval.Ore
