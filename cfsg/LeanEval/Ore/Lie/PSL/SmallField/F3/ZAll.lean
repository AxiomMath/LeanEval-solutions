module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZStep
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZBase
public import LeanEval.Ore.Lie.PSL.SmallField.F3.ZSplit

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix CFSG.LeanEval.Ore.F2

variable {K : Type*} [Field K]

theorem T_all3 [Fintype K] (hK : Fintype.card K = 3) :
    ∀ (j : ℕ) (A : Matrix (Fin (j + 3)) (Fin (j + 3)) K), GoodZ A →
      ∀ c0 r0 : Fin (j + 3) → K, c0 ≠ 0 → r0 ≠ 0 → RFactZ A c0 r0 := by
  intro j
  induction j with
  | zero => exact fun A hA c0 r0 hc hr => T3Z hK A hA c0 r0 hc hr
  | succ j ih =>
    intro A hA c0 r0 hc hr
    obtain ⟨T, Ti, r, c, D', h1, h2, hTA, hc0, hr0, hcne, hrne, hD⟩ :=
      split_exists3 hK (j + 2) (by omega) A hA c0 r0 hc hr
    have hf := ih D' hD c r hcne hrne
    have hs := stepZ (by omega) D' c r hf (T *ᵥ c0) (r0 ᵥ* Ti) hc0 hr0
    rw [← hTA] at hs
    have h3 := rfactZ_conj (by omega) Ti T h2 h1 hs
    have eA : Ti * (T * A * Ti) * T = A := by
      calc Ti * (T * A * Ti) * T = (Ti * T) * A * (Ti * T) := by simp only [mul_assoc]
        _ = A := by rw [h2]; simp
    have ec : Ti *ᵥ (T *ᵥ c0) = c0 := by simp [mulVec_mulVec, h2]
    have er : (r0 ᵥ* Ti) ᵥ* T = r0 := by simp [vecMul_vecMul, h2]
    rwa [eA, ec, er] at h3

end CFSG.LeanEval.Ore.F3
