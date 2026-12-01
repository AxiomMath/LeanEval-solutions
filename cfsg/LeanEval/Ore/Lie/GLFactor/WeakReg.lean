module

public import LeanEval.Ore.Lie.POmegaOdd.Weak
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import LeanEval.Ore.Lie.GLFactor.Repeated
public import LeanEval.Ore.Lie.GLFactor.WeakSmall3
public import LeanEval.Ore.Lie.GLFactor.Q5Even

/-!
# Shared GL_n factorisation with weakly regular factors (Ω_{2n+1}, Ω^±, ... small fields)

`WeakReg s` (`POmegaOdd/Weak.lean`): `det (s - 1) ≠ 0` and `det (∧²s - 1) ≠ 0`, i.e. no eigenvalue `1` and
no two eigenvalues (distinct indices) with product `1`.  Valid in every characteristic (in char 2, `IsSquare` is
automatic).  The conjugation `h` is free: the Levi element `Lev(h)` normalises `Q^±`.

Numerics (random search per class; `POmegaOdd/scripts_gl_factor_samp.py.txt`): holds for every non-scalar
`P ∈ SL_n(F_q)` for (q,n) ∈ {(3,3),(3,4),(3,5),(5,3),(5,4),(7,3)}, with `s` of characteristic polynomial
`(X-ν)·p`, `ν ≠ 1`, `p` irreducible of degree `n-1` not self-reciprocal.  See `POmegaOdd/SMALL_PROOF.md`.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

/-- **GLF.weak_factor_core** (open): the remaining fields `q ∈ {2, 3}`. -/
theorem GLF.weak_factor_core (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : ¬ ((Odd n ∧ 5 ≤ Nat.card K) ∨ 7 ≤ Nat.card K)) (hq4 : Nat.card K ≠ 4) (hq5 : Nat.card K ≠ 5) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hP : P = 1 ∨ ∀ c : K, (P : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (hq2 : Nat.card K = 2 → ((P : Matrix (Fin n) (Fin n) K) - 1).rank ≠ 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  have h7 : Nat.card K < 7 := by omega
  exact weak_factor_core_two_three hn (card_two_or_three h7 hq4 hq5) P hdet hP hq2

/-- **GLF.weak_factor**.  `P ∈ SL_n(K)` is `GL`-conjugate to `s · (g₀ s g₀⁻¹)⁻¹` with `s`, `g₀ s g₀⁻¹`
weakly regular and `det s`, `det g₀` squares, provided `P = 1` or `P` is not scalar. -/
theorem GLF.weak_factor (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K] (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hP : P = 1 ∨ ∀ c : K, (P : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (hq2 : Nat.card K = 2 → ((P : Matrix (Fin n) (Fin n) K) - 1).rank ≠ 1) :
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
      · exact GLF.weak_factor_core n hn K hq hq4 hq5 P hdet hP hq2

end CFSG.LeanEval.Ore
