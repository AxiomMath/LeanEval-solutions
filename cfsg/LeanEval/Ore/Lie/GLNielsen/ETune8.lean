module

public import LeanEval.Ore.Lie.GLNielsen.ETune7

/-!
# The linear map controlling the high coefficients (parameter `y`)
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {s : ℕ} [NeZero s]
  {U : Matrix (Fin s) (Fin s) K} {m : ℕ}

theorem yt_add (y y' : Fin s → K) : yt m (y + y') = yt m y + yt m y' := by
  funext i; simp only [yt, Pi.add_apply]; split_ifs <;> simp

theorem yt_smul (a : K) (y : Fin s → K) : yt m (a • y) = a • yt m y := by
  funext i; simp only [yt, Pi.smul_apply]; split_ifs <;> simp

/-- the map `y ↦ (yt · κ_t)_{t<k}`, padded with the identity on the unused coordinates -/
@[expose] noncomputable def Ltwo (U : Matrix (Fin s) (Fin s) K) (m : ℕ) (hms : m < s) :
    (Fin s → K) →ₗ[K] (Fin s → K) where
  toFun y := fun σ => if h : σ.val < s - m then yt m y ⬝ᵥ kap (N0f U m) σ.val
    else y ⟨σ.val - (s - m), by omega⟩
  map_add' y y' := by
    funext σ
    simp only [Pi.add_apply]
    split_ifs
    · rw [yt_add, add_dotProduct]
    · rfl
  map_smul' a y := by
    funext σ
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [yt_smul, smul_dotProduct, smul_eq_mul]
    · rfl

theorem Ltwo_injective (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0)
    (hm : 0 < m) (hms : m < s) : Function.Injective (Ltwo U m hms) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  have hN := regUp_N0f (m := m) hU hd
  have hlow : ∀ j : Fin s, j.val < m → y j = 0 := by
    intro j hj
    have := congrFun hy ⟨j.val + (s - m), by omega⟩
    simp only [Ltwo, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [dif_neg (show ¬ (j.val + (s - m) < s - m) by omega)] at this
    have e : (⟨(⟨j.val + (s - m), by omega⟩ : Fin s).val - (s - m), by omega⟩ : Fin s) = j :=
      Fin.ext (by simp only; omega)
    rw [e] at this; exact this
  have hyt : yt m y = y := by
    funext j
    by_cases h : m ≤ j.val
    · simp [yt, h]
    · simp [yt, h, hlow j (by omega)]
  by_contra hne
  have hne' : ∃ j, y j ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j1, hj1⟩ := hne'
  set S : Finset (Fin s) := Finset.univ.filter fun j => y j ≠ 0 with hS
  have hSne : S.Nonempty := ⟨j1, by simp [hS, hj1]⟩
  set j0 := S.min' hSne with hj0
  have hj0S : y j0 ≠ 0 := by simpa [hS] using S.min'_mem hSne
  have hj0m : m ≤ j0.val := by
    by_contra h; exact hj0S (hlow j0 (by omega))
  have hmin : ∀ j : Fin s, j < j0 → y j = 0 := by
    intro j hj
    by_contra h
    have : j ∈ S := by simp [hS, h]
    exact absurd (S.min'_le j this) (not_le.2 hj)
  have hσ : s - 1 - j0.val < s := by omega
  have key := congrFun hy ⟨s - 1 - j0.val, hσ⟩
  simp only [Ltwo, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at key
  rw [dif_pos (show s - 1 - j0.val < s - m by omega), hyt] at key
  simp only [dotProduct] at key
  rw [Finset.sum_eq_single j0] at key
  · have hl := kap_lead hN (s - 1 - j0.val) hσ
    have e : (⟨s - 1 - (s - 1 - j0.val), by omega⟩ : Fin s) = j0 := Fin.ext (by simp only; omega)
    rw [e] at hl
    exact mul_ne_zero hj0S hl key
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hmin j h, zero_mul]
    · rw [kap_supp hN (s - 1 - j0.val) j (by have : j0.val < j.val := h; omega), mul_zero]
  · simp

end CFSG.LeanEval.Ore.GLNielsen
