module

public import LeanEval.Ore.Lie.GLNielsen.ETune10

/-!
# Solving for `(ζ, y)`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {s : ℕ} [NeZero s]
  {U : Matrix (Fin s) (Fin s) K} {m : ℕ}

theorem yt_dot_kap_high (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0)
    (hm : 0 < m) (y : Fin s → K) {t : ℕ} (ht : s - m ≤ t) :
    yt m y ⬝ᵥ kap (N0f U m) t = 0 := by
  simp only [dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : m ≤ i.val
  · rw [kap_supp (regUp_N0f hU hd) t i (by omega), mul_zero]
  · simp [yt, h]

theorem exists_zeta_y (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0)
    (hm : 0 < m) (hms : m < s) (τ : ℕ → K) :
    ∃ ζ y : Fin s → K, ∀ t, t + 1 < s →
      (rfixf U m + yt m y) ⬝ᵥ kap (Npert U m ζ) t = τ t := by
  classical
  set N0 := N0f U m with hN0
  let T1 : Fin s → K := fun σ => if σ.val + 1 < m then
    τ (s - m + σ.val) - rfixf U m ⬝ᵥ kap N0 (s - m + σ.val) else 0
  obtain ⟨ζ0, hζ0⟩ := LinearMap.surjective_of_injective (Lone_injective hU hd hm hms) T1
  let T2 : Fin s → K := fun σ => if σ.val < s - m then
    τ σ.val - rfixf U m ⬝ᵥ kap N0 σ.val - ∑ b ∈ Finset.range σ.val, kap N0 b ⟨m, hms⟩ *
      (rfixf U m ⬝ᵥ (((N0) ^ (σ.val - 1 - b)) *ᵥ zt m ζ0)) else 0
  obtain ⟨y0, hy0⟩ := LinearMap.surjective_of_injective (Ltwo_injective hU hd hm hms) T2
  refine ⟨ζ0, y0, fun t ht => ?_⟩
  rw [rho_formula hU hd hms ζ0 y0 t, add_dotProduct]
  by_cases htk : t < s - m
  · have key := congrFun hy0 ⟨t, by omega⟩
    simp only [Ltwo, LinearMap.coe_mk, AddHom.coe_mk, T2] at key
    rw [dif_pos htk, if_pos htk] at key
    rw [key]; abel
  · have hσ : t - (s - m) + 1 < m := by omega
    have key := congrFun hζ0 ⟨t - (s - m), by omega⟩
    simp only [Lone, LinearMap.coe_mk, AddHom.coe_mk, T1] at key
    rw [if_pos hσ, if_pos hσ] at key
    have e : s - m + (t - (s - m)) = t := by omega
    rw [e] at key
    rw [yt_dot_kap_high hU hd hm y0 (by omega), add_zero]
    have key' : ∑ b ∈ Finset.range t, kap N0 b ⟨m, hms⟩ *
        (rfixf U m ⬝ᵥ ((N0 ^ (t - 1 - b)) *ᵥ zt m ζ0)) = τ t - rfixf U m ⬝ᵥ kap N0 t := key
    rw [key']; abel

end CFSG.LeanEval.Ore.GLNielsen
