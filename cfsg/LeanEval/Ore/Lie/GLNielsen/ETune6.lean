module

public import LeanEval.Ore.Lie.GLNielsen.ETune5

/-!
# Injectivity of `Lone` (hence bijectivity)
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {s : ℕ} [NeZero s]
  {U : Matrix (Fin s) (Fin s) K} {m : ℕ}

theorem kap_apply_m_eq_zero (hN : RegUp (N0f U m)) (hm : 0 < m) (hms : m < s) {b : ℕ} (hb : s - m ≤ b) :
    kap (N0f U m) b ⟨m, hms⟩ = 0 :=
  kap_supp hN b ⟨m, hms⟩ (show s - 1 - b < m by omega)

theorem rfix_dot_of_ker (hU : ∀ i j : Fin s, j < i → U i j = 0) (hd : ∀ i, U i i ≠ 0)
    (hm : 0 < m) {u : Fin s → K} (hu0 : u ≠ 0) (hu : (N0f U m) *ᵥ u = 0) :
    rfixf U m ⬝ᵥ u ≠ 0 := by
  have hs := (regUp_N0f (m := m) hU hd).ker_supp hu
  have h0 : u ⟨0, NeZero.pos s⟩ ≠ 0 := by
    intro h
    apply hu0
    funext i
    by_cases hi : i.val = 0
    · have : i = ⟨0, NeZero.pos s⟩ := Fin.ext hi
      rw [this]; exact h
    · exact hs i (by omega)
  simp only [dotProduct]
  rw [Finset.sum_eq_single (⟨0, NeZero.pos s⟩ : Fin s)]
  · simp only [rfixf, if_pos hm]
    exact mul_ne_zero (hd _) h0
  · intro j _ hj
    rw [hs j (by have : j.val ≠ 0 := fun h => hj (Fin.ext h); omega), mul_zero]
  · simp

end CFSG.LeanEval.Ore.GLNielsen
