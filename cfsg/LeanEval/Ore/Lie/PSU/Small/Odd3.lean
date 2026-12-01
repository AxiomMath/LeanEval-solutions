module

public import LeanEval.Ore.Lie.PSU.Small.Odd2

/-!
# Odd `n`, GL-level Levi data: `leviFactorO_of_data` (and the invertibility lemmas for the fixed-point conditions)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem isUnit_twist (c : Matrix (Fin m) (Fin m) K) (hc : IsUnit c) :
    IsUnit (Jm K m * adjM σ c * Jm K m) := by
  obtain ⟨u, rfl⟩ := hc
  have j := Jm_mul_Jm (K := K) m
  have hJ : IsUnit (Jm K m) := ⟨⟨Jm K m, Jm K m, j, j⟩, rfl⟩
  have hA : IsUnit (adjM σ (u : Matrix (Fin m) (Fin m) K)) := by
    refine ⟨⟨adjM σ (u : Matrix (Fin m) (Fin m) K), adjM σ ((u⁻¹ : Units _) : Matrix (Fin m) (Fin m) K), ?_, ?_⟩, rfl⟩
    · rw [← adjM_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, adjM_one]
    · rw [← adjM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, adjM_one]
  exact (hJ.mul hA).mul hJ

theorem twist_sub_one (c : Matrix (Fin m) (Fin m) K) :
    Jm K m * adjM σ c * Jm K m - 1 = Jm K m * adjM σ (c - 1) * Jm K m := by
  have j := Jm_mul_Jm (K := K) m
  rw [adjM_sub, adjM_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, j]

theorem fixed_left {n p : ℕ} (c : Matrix (Fin n) (Fin n) K) (hc : IsUnit (c - 1))
    (u : Matrix (Fin n) (Fin p) K) (h : c * u = u) : u = 0 := by
  have h0 : (c - 1) * u = 0 := by rw [Matrix.sub_mul, h, Matrix.one_mul, sub_self]
  obtain ⟨w, hw⟩ := hc
  have : u = ((w⁻¹ : Units _) : Matrix (Fin n) (Fin n) K) * ((c - 1) * u) := by
    rw [← hw, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
  rw [this, h0, Matrix.mul_zero]

theorem fixed_right {n p : ℕ} (c : Matrix (Fin n) (Fin n) K) (hc : IsUnit (c - 1))
    (x : Matrix (Fin p) (Fin n) K) (h : x * c = x) : x = 0 := by
  have h0 : x * (c - 1) = 0 := by rw [Matrix.mul_sub, h, Matrix.mul_one, sub_self]
  obtain ⟨w, hw⟩ := hc
  have : x = (x * (c - 1)) * ((w⁻¹ : Units _) : Matrix (Fin n) (Fin n) K) := by
    rw [← hw, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
  rw [this, h0, Matrix.zero_mul]

/-- the odd analogue of `leviFactor_of_k`, with the fixed-point conditions reduced to
`hU`, `hV` (as in the even case) and invertibility of `a - 1`, `a⁻¹ l - 1`. -/
theorem leviFactorO_of_k_det (hσ : ∀ x, σ (σ x) = x) (a l : GL (Fin m) K)
    (k : GL (Fin (m + 1 + m)) K)
    (ha : (a : Matrix (Fin m) (Fin m) K).det = σ (a : Matrix (Fin m) (Fin m) K).det)
    (hk : k ∈ SUn σ (m + 1 + m))
    (hconj : k * (levEltO σ m a 1)⁻¹ * k⁻¹ = (levEltO σ m a 1)⁻¹ * levEltO σ m l 1)
    (hU : ∀ X : Matrix (Fin m) (Fin m) K,
      (a : Matrix (Fin m) (Fin m) K) * X * (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) = X →
      X = 0)
    (hV : ∀ Y : Matrix (Fin m) (Fin m) K,
      (Jm K m * adjM σ (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y *
        (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Y → Y = 0)
    (ha1 : ((a : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0)
    (hb1 : (((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0) :
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l 1) := by
  have uA : IsUnit ((a : Matrix (Fin m) (Fin m) K) - 1) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 ha1)
  have uB : IsUnit (((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hb1)
  have uBi : IsUnit ((((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1) := by
    have : (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1 =
        -((((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          (((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1)) := by
      rw [Matrix.mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]; abel
    rw [this]
    exact ((a⁻¹ * l)⁻¹.isUnit.mul uB).neg
  refine leviFactorO_of_k hσ a l k ha hk hconj (fun u hu => fixed_left _ uA u hu) hU
    (fun x hx => fixed_right _ ?_ x hx) (fun v hv => fixed_right _ uBi v hv) hV
    (fun Y hY => fixed_left _ ?_ Y hY)
  · rw [twist_sub_one]; exact isUnit_twist _ uA
  · rw [twist_sub_one]; exact isUnit_twist _ uBi

/-- **Odd analogue of `leviFactor_of_data`** for `levEltO l 1`:  GL-level data `(a, Q)` with
`Q a⁻¹ Q⁻¹ = a⁻¹ l`, the even regularity conditions, and invertibility of `a - 1` and `a⁻¹ l - 1`
(the fixed points of the Heisenberg `u`-parts). -/
theorem leviFactorO_of_data (hσ : ∀ x, σ (σ x) = x) (a l Q : GL (Fin m) K)
    (ha : (a : Matrix (Fin m) (Fin m) K).det = σ (a : Matrix (Fin m) (Fin m) K).det)
    (hQ : (Q : Matrix (Fin m) (Fin m) K).det = σ (Q : Matrix (Fin m) (Fin m) K).det)
    (hconj : Q * a⁻¹ * Q⁻¹ = a⁻¹ * l)
    (hU : ∀ X : Matrix (Fin m) (Fin m) K,
      (a : Matrix (Fin m) (Fin m) K) * X * (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) = X →
      X = 0)
    (hV : ∀ Y : Matrix (Fin m) (Fin m) K,
      (Jm K m * adjM σ (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y *
        (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Y → Y = 0)
    (ha1 : ((a : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0)
    (hb1 : (((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0) :
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l 1) := by
  have hd1 : ((1 : Kˣ) : K) * σ ((1 : Kˣ) : K) = 1 := by simp
  have hk : levEltO σ m Q 1 ∈ SUn σ (m + 1 + m) :=
    (levEltO_mem_SUn_iff hσ Q 1 hd1).2 (by simpa using hQ)
  have hconj' : levEltO σ m Q 1 * (levEltO σ m a 1)⁻¹ * (levEltO σ m Q 1)⁻¹ =
      (levEltO σ m a 1)⁻¹ * levEltO σ m l 1 := by
    rw [levEltO_inv_one, levEltO_inv_one]
    have e1 := levEltO_mul (σ := σ) Q a⁻¹ 1 1
    have e2 := levEltO_mul (σ := σ) (Q * a⁻¹) Q⁻¹ (1 * 1) 1
    have e3 := levEltO_mul (σ := σ) a⁻¹ l 1 1
    simp only [mul_one] at e1 e2 e3
    rw [← e3, ← hconj, e2, e1]
  exact leviFactorO_of_k_det hσ a l _ ha hk hconj' hU hV ha1 hb1

end CFSG.LeanEval.Ore.SUn.Cell
