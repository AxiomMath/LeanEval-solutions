module

public import LeanEval.Ore.Lie.GLFactor.WeakReg
public import LeanEval.Ore.Lie.GLFactor.WeakSmall3

/-!
# `GLF.weak_factor_odd`: the shared `GLF.weak_factor` for odd characteristic (no `q = 2` input)

For odd `q` the only inputs beyond `q ≥ 4` are the `q = 3` lemmas, so the `q = 2` master lemmas are not used.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

theorem GLF.weak_factor_odd (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K] (h2 : (2 : K) ≠ 0)
    (P : GL (Fin n) K) (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hP : P = 1 ∨ ∀ c : K, (P : Matrix (Fin n) (Fin n) K) ≠ c • 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  by_cases hq : (Odd n ∧ 5 ≤ Nat.card K) ∨ 7 ≤ Nat.card K
  · exact weak_factor_rep n hn hq P hdet hP
  · by_cases hq4 : Nat.card K = 4
    · exact weak_factor_four n hn hq4 P hdet hP
    · by_cases hq5 : Nat.card K = 5
      · exact weak_factor_q5even hq5 n hn (by
          rcases Nat.even_or_odd n with h | h
          · exact h
          · exact absurd (Or.inl ⟨h, by omega⟩) hq) P hdet hP
      · have h7 : Nat.card K < 7 := by omega
        rcases card_two_or_three h7 hq4 hq5 with hK | hK
        · exact absurd (GLCore.two_eq_zero_of_card_two hK) h2
        · by_cases hG : GLCore.Good3 (P : Matrix (Fin n) (Fin n) K)
          · obtain ⟨s, g₀, h1, h2', h3, h4, h5⟩ := weak_factor_three_good hK hn P hdet hG
            exact ⟨1, s, g₀, h1, h2', h3, h4, by simpa using h5⟩
          · exact weak_factor_three_exc hK hn P hdet hG hP

end CFSG.LeanEval.Ore
