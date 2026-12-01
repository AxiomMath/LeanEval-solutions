module

public import LeanEval.Ore.Lie.GLNielsen.ETune4
public import LeanEval.Ore.Lie.GLNielsen.RegNil4

/-!
# The linear map controlling the low coefficients (parameter `ζ`)
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {s : ℕ} [NeZero s]
  {U : Matrix (Fin s) (Fin s) K} {m : ℕ}

theorem zt_add (ζ ζ' : Fin s → K) : zt m (ζ + ζ') = zt m ζ + zt m ζ' := by
  funext i; simp only [zt, Pi.add_apply]; split_ifs <;> simp

theorem zt_smul (a : K) (ζ : Fin s → K) : zt m (a • ζ) = a • zt m ζ := by
  funext i; simp only [zt, Pi.smul_apply]; split_ifs <;> simp

/-- the map `ζ ↦ (ρ_{k+σ} - const)_σ`, padded with the identity on the unused coordinates -/
@[expose] noncomputable def Lone (U : Matrix (Fin s) (Fin s) K) (m : ℕ) (hms : m < s) :
    (Fin s → K) →ₗ[K] (Fin s → K) where
  toFun ζ := fun σ => if σ.val + 1 < m then
      ∑ b ∈ Finset.range (s - m + σ.val), kap (N0f U m) b ⟨m, hms⟩ *
        (rfixf U m ⬝ᵥ (((N0f U m) ^ (s - m + σ.val - 1 - b)) *ᵥ zt m ζ)) else ζ σ
  map_add' ζ ζ' := by
    funext σ
    simp only [Pi.add_apply]
    split_ifs
    · simp [zt_add, Matrix.mulVec_add, dotProduct_add, mul_add, Finset.sum_add_distrib]
    · rfl
  map_smul' a ζ := by
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · simp [zt_smul, Matrix.mulVec_smul, dotProduct_smul, Finset.mul_sum, mul_left_comm]
    · rfl

end CFSG.LeanEval.Ore.GLNielsen
