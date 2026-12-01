module

public import LeanEval.Ore.Lie.PSU.Small.OddSwap4
public import LeanEval.Ore.Lie.PSU.Small.Swap6

/-!
# GL-level Levi data bundles (direct and swap) and their `LeviFactor` consequences

`DirectBundle σ m l`: `(a, Q)` with `Q a⁻¹ Q⁻¹ = a⁻¹ l` and the regularity conditions.
`SwapBundle σ m l`: the data of `leviFactor_of_data_swap`.
`leviFactorEven_of_bundle`, `leviFactorOdd_of_bundle` turn either into `LeviFactor`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- direct form: `det l = 1`, `a⁻¹ ~ a⁻¹ l` -/
@[expose] def DirectBundle (σ : K →+* K) (m : ℕ) (l : GL (Fin m) K) : Prop :=
  ∃ a Q : GL (Fin m) K,
    (a : Matrix (Fin m) (Fin m) K).det = σ (a : Matrix (Fin m) (Fin m) K).det ∧
    (Q : Matrix (Fin m) (Fin m) K).det = σ (Q : Matrix (Fin m) (Fin m) K).det ∧
    Q * a⁻¹ * Q⁻¹ = a⁻¹ * l ∧
    (∀ X : Matrix (Fin m) (Fin m) K,
      (a : Matrix (Fin m) (Fin m) K) * X * (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) = X →
      X = 0) ∧
    (∀ Y : Matrix (Fin m) (Fin m) K,
      (Jm K m * adjM σ (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y *
        (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Y → Y = 0) ∧
    ((a : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0 ∧
    (((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0

/-- swap form: `det l ≠ 1`, one eigenvalue exchanged under `σ` -/
@[expose] def SwapBundle (σ : K →+* K) (m : ℕ) (l : GL (Fin m) K) : Prop :=
  ∃ (e0 : Fin m) (a R R' D1 D2 : GL (Fin m) K) (mu : K), mu ≠ 0 ∧
    R * a⁻¹ * R⁻¹ = D1 ∧ R' * (a⁻¹ * l) * R'⁻¹ = D2 ∧
    (D1 : Matrix (Fin m) (Fin m) K) * P0 K e0 = mu⁻¹ • P0 K e0 ∧
    P0 K e0 * (D1 : Matrix (Fin m) (Fin m) K) = mu⁻¹ • P0 K e0 ∧
    (D2 : Matrix (Fin m) (Fin m) K) = D1 + (σ mu - mu⁻¹) • P0 K e0 ∧
    (a : Matrix (Fin m) (Fin m) K).det = σ (a : Matrix (Fin m) (Fin m) K).det ∧
    (∀ X : Matrix (Fin m) (Fin m) K,
      (a : Matrix (Fin m) (Fin m) K) * X * (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) = X →
      X = 0) ∧
    (∀ Y : Matrix (Fin m) (Fin m) K,
      (Jm K m * adjM σ (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y *
        (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Y → Y = 0) ∧
    ((a : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0 ∧
    (((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0

theorem leviFactorEven_of_bundle (hσ : ∀ x, σ (σ x) = x)
    (hH90 : ∀ ε : K, ε * σ ε = 1 → ∃ t : K, t ≠ 0 ∧ t = ε * σ t) (l : GL (Fin m) K)
    (h : DirectBundle σ m l ∨ SwapBundle σ m l) :
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l) := by
  rcases h with ⟨a, Q, ha, hQ, hconj, hU, hV, -, -⟩ | ⟨e0, a, R, R', D1, D2, mu, hmu, hD1, hD2, h1, h1', hD21,
    ha, hU, hV, -, -⟩
  · exact leviFactor_of_data hσ a l Q ha hQ hconj hU hV
  · exact leviFactor_of_data_swap hσ e0 a l R R' D1 D2 mu hmu hD1 hD2 h1 h1' hD21 ha hH90 hU hV

theorem leviFactorOdd_of_bundle (hσ : ∀ x, σ (σ x) = x)
    (hH90 : ∀ ε : K, ε * σ ε = 1 → ∃ t : K, t ≠ 0 ∧ t = ε * σ t) (l : GL (Fin m) K)
    (h : DirectBundle σ m l ∨ SwapBundle σ m l) :
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l 1) := by
  rcases h with ⟨a, Q, ha, hQ, hconj, hU, hV, ha1, hb1⟩ | ⟨e0, a, R, R', D1, D2, mu, hmu, hD1, hD2, h1, h1',
    hD21, ha, hU, hV, ha1, hb1⟩
  · exact leviFactorO_of_data hσ a l Q ha hQ hconj hU hV ha1 hb1
  · exact leviFactorO_of_data_swap hσ e0 a l R R' D1 D2 mu hmu hD1 hD2 h1 h1' hD21 ha hH90 hU hV ha1 hb1

end CFSG.LeanEval.Ore.SUn.Cell
