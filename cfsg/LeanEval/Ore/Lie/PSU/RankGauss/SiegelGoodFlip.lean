module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelOK

/-!
# `GoodFlip` from the invertible and singular cases
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [CharP K 2] {σ : K →+* K}

theorem goodFlip_of
    (hinv : ∀ {S a : Matrix (Fin 3) (Fin 3) K}, HermM σ S → S.det ≠ 0 → a.det = 1 →
      ∃ T : Matrix (Fin 3) (Fin 3) K, HermM σ T ∧ (1 + T * S).det = 1 ∧ OKcore ((1 + T * S) * a))
    (hsing : ∀ {S a : Matrix (Fin 3) (Fin 3) K}, HermM σ S → S ≠ 0 → S.det = 0 → a.det = 1 →
      ∃ T : Matrix (Fin 3) (Fin 3) K, HermM σ T ∧ (1 + T * S).det = 1 ∧ OKcore ((1 + T * S) * a)) :
    GoodFlip σ := by
  intro S a hS hS0 ha
  by_cases hd : S.det = 0
  · exact hsing hS hS0 hd ha
  · exact hinv hS hd ha

end CFSG.LeanEval.Ore.SUn
