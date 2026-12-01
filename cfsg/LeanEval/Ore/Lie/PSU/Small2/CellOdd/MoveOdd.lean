module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Rank1

/-!
# The rank-one Heisenberg move (odd `n`, leaf (II))
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- the column `e` with `Φ = 1 + e p†` -/
@[expose] def eOf (σ : K →+* K) (Y1 : Matrix (Fin m) (Fin m) K) (Y2 : Matrix (Fin m) (Fin 1) K)
    (p : Matrix (Fin m) (Fin 1) K) (lam c1 : K) : Matrix (Fin m) (Fin 1) K :=
  -(c1 • (Y1 * Jm K m * p)) + σ lam • Y2

theorem move_odd (hσ : ∀ x, σ (σ x) = x) {x z : GL (Fin (m + 1 + m)) K} (hx : x ∈ radUO σ m)
    (hz : z ∈ radVO σ m) {v : Matrix (Fin 1) (Fin m) K} {Y1 : Matrix (Fin m) (Fin m) K}
    {Y2 : Matrix (Fin m) (Fin 1) K}
    (hzY : rrO K m (z : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = lowB m v Y1 Y2)
    (l : GL (Fin m) K) (d : Kˣ) (hg : x * levEltO σ m l d * z ∈ SUn σ (m + 1 + m))
    (p : Matrix (Fin m) (Fin 1) K) (lam c1 : K) (hc1 : c1 + σ c1 = lam * σ lam)
    (hunit : IsUnit (1 + eOf σ Y1 Y2 p lam c1 * adjM σ p)) :
    ∃ c ∈ radUO σ m, ∃ x' ∈ radUO σ m, ∃ z' ∈ radVO σ m, ∃ (l' : GL (Fin m) K) (d' : Kˣ),
      (d' : K) * σ d' = 1 ∧
      (l' : Matrix (Fin m) (Fin m) K).det * d' = σ (l' : Matrix (Fin m) (Fin m) K).det ∧
      c * (x * levEltO σ m l d * z) * c⁻¹ = x' * levEltO σ m l' d' * z' ∧
      Dm σ l' = Dm σ l * (1 + eOf σ Y1 Y2 p lam c1 * adjM σ p) := by
  have hphi := phi_alg (σ := σ) Y1 Y2 p lam c1
  have he : eOf σ Y1 Y2 p lam c1 * adjM σ p =
      Y1 * (-X1Par σ p lam c1 + uPar p lam * X2Par σ p lam) + Y2 * (-X2Par σ p lam) := by
    rw [hphi]; rfl
  rw [he] at hunit ⊢
  exact conjU_odd hσ hx hz hzY l d hg (u := uPar p lam) (X1 := X1Par σ p lam c1)
    (X2 := X2Par σ p lam) rfl (hX1_par hσ p lam c1 hc1) hunit

end CFSG.LeanEval.Ore.SUn.Cell
