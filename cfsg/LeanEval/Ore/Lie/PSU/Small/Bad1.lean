module

public import LeanEval.Ore.Lie.PSU.Small.LeviData
public import LeanEval.Ore.Lie.PSU.Small.Regular

/-!
# Bad Levi elements, infrastructure: single-eigenvalue Levi data

If `a = λ + nilpotent` and `b⁻¹ = μ + nilpotent` with `N(λ), N(μ) ≠ 1`, the regularity hypotheses `hU`, `hV`
of `leviFactor_of_data` hold (`no_fixed_nilp`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem adjM_pow (N : Matrix (Fin m) (Fin m) K) (k : ℕ) : adjM σ (N ^ k) = (adjM σ N) ^ k := by
  induction k with
  | zero => simp [adjM_one]
  | succ k ih => rw [pow_succ, adjM_mul, ih, pow_succ']

theorem isNilpotent_twist (N : Matrix (Fin m) (Fin m) K) (hN : IsNilpotent N) :
    IsNilpotent (Jm K m * adjM σ N * Jm K m) := by
  obtain ⟨k, hk⟩ := hN
  have j := Jm_mul_Jm (K := K) m
  have key : ∀ k : ℕ, (Jm K m * adjM σ N * Jm K m) ^ k = Jm K m * adjM σ (N ^ k) * Jm K m := by
    intro k
    induction k with
    | zero => simp [adjM_one, j]
    | succ k ih =>
      rw [pow_succ, ih, adjM_pow, ← adjM_pow, pow_succ', adjM_mul]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (Jm K m) (Jm K m), j, Matrix.one_mul]
  exact ⟨k, by rw [key, hk, adjM_zero]; simp⟩

theorem hU_of_nilp (a : Matrix (Fin m) (Fin m) K) (lam : K)
    (ha : IsNilpotent (a - lam • (1 : Matrix (Fin m) (Fin m) K))) (hlam : lam * σ lam ≠ 1)
    (X : Matrix (Fin m) (Fin m) K) (h : a * X * (Jm K m * adjM σ a * Jm K m) = X) : X = 0 := by
  have j := Jm_mul_Jm (K := K) m
  refine CFSG.LeanEval.Ore.SUn.Regular.no_fixed_nilp (Jm K m * adjM σ a * Jm K m) a X (σ lam) lam ?_ ha hlam h
  have := isNilpotent_twist (σ := σ) _ ha
  convert this using 1
  rw [adjM_sub, adjM_smul, adjM_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, j,
    Matrix.mul_assoc]

theorem hV_of_nilp (b : Matrix (Fin m) (Fin m) K) (mu : K)
    (hb : IsNilpotent (b - mu • (1 : Matrix (Fin m) (Fin m) K))) (hmu : mu * σ mu ≠ 1)
    (Y : Matrix (Fin m) (Fin m) K) (h : (Jm K m * adjM σ b * Jm K m) * Y * b = Y) : Y = 0 := by
  have j := Jm_mul_Jm (K := K) m
  refine CFSG.LeanEval.Ore.SUn.Regular.no_fixed_nilp b (Jm K m * adjM σ b * Jm K m) Y mu (σ mu) hb ?_
    (by rw [mul_comm]; exact hmu) h
  have := isNilpotent_twist (σ := σ) _ hb
  convert this using 1
  rw [adjM_sub, adjM_smul, adjM_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, j,
    Matrix.mul_assoc]

theorem leviFactor_of_nilp (hσ : ∀ x, σ (σ x) = x) (a l Q : GL (Fin m) K) (lam mu : K)
    (ha : IsNilpotent ((a : Matrix (Fin m) (Fin m) K) - lam • 1))
    (hb : IsNilpotent ((((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - mu • 1))
    (hlam : lam * σ lam ≠ 1) (hmu : mu * σ mu ≠ 1)
    (hdeta : (a : Matrix (Fin m) (Fin m) K).det = σ (a : Matrix (Fin m) (Fin m) K).det)
    (hdetQ : (Q : Matrix (Fin m) (Fin m) K).det = σ (Q : Matrix (Fin m) (Fin m) K).det)
    (hconj : Q * a⁻¹ * Q⁻¹ = a⁻¹ * l) :
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l) :=
  leviFactor_of_data hσ a l Q hdeta hdetQ hconj
    (fun X h => hU_of_nilp _ lam ha hlam X h) (fun Y h => hV_of_nilp _ mu hb hmu Y h)

end CFSG.LeanEval.Ore.SUn.Cell
