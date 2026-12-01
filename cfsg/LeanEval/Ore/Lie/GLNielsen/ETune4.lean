module

public import LeanEval.Ore.Lie.GLNielsen.ETune3

/-!
# The coefficients `ρ_t`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {s : ℕ} [NeZero s]
  {U : Matrix (Fin s) (Fin s) K} {m : ℕ}

theorem zt_suppLT (ζ : Fin s → K) : SuppLT (m - 1) (zt m ζ) := by
  intro i hi
  simp only [zt]
  rw [if_neg]
  omega

theorem pow_zt_supp (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0) (ζ : Fin s → K)
    (a : ℕ) : SuppLT (m - 1 - a) (((N0f U m) ^ a) *ᵥ zt m ζ) :=
  (regUp_N0f hU hd).suppLT_pow (zt_suppLT ζ) a

theorem evm_dot_pow_zt (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0)
    (hms : m < s) (ζ : Fin s → K) (a : ℕ) :
    evm K s m ⬝ᵥ (((N0f U m) ^ a) *ᵥ zt m ζ) = 0 := by
  rw [dotProduct_evm m hms]
  exact pow_zt_supp hU hd ζ a ⟨m, hms⟩ (by simp only; omega)

theorem yt_dot_pow_zt (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0)
    (ζ y : Fin s → K) (a : ℕ) : yt m y ⬝ᵥ (((N0f U m) ^ a) *ᵥ zt m ζ) = 0 := by
  simp only [dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : m ≤ i.val
  · rw [pow_zt_supp hU hd ζ a i (by omega), mul_zero]
  · simp [yt, h]

theorem rho_formula (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0)
    (hms : m < s) (ζ y : Fin s → K) (t : ℕ) :
    (rfixf U m + yt m y) ⬝ᵥ kap (Npert U m ζ) t =
      (rfixf U m + yt m y) ⬝ᵥ kap (N0f U m) t +
        ∑ b ∈ Finset.range t, kap (N0f U m) b ⟨m, hms⟩ *
          (rfixf U m ⬝ᵥ (((N0f U m) ^ (t - 1 - b)) *ᵥ zt m ζ)) := by
  unfold kap Npert
  rw [pert_pow _ _ _ (evm_dot_pow_zt hU hd hms ζ) _ t, dotProduct_add, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_evm m hms, add_dotProduct,
    yt_dot_pow_zt hU hd ζ y, add_zero]

end CFSG.LeanEval.Ore.GLNielsen
