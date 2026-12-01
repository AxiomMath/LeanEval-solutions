module

public import LeanEval.Ore.Lie.PSU.Small.OddSwap3
public import LeanEval.Ore.Lie.PSU.Small.Swap5

/-!
# Odd `n`: the swap lemma
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem levEltO_mul1 (l1 l2 : GL (Fin m) K) :
    levEltO σ m (l1 * l2) 1 = levEltO σ m l1 1 * levEltO σ m l2 1 := by
  have := levEltO_mul (σ := σ) l1 l2 1 1
  simpa using this

theorem levEltO_mem_Un' (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K) :
    levEltO σ m l 1 ∈ Un σ (m + 1 + m) := levEltO_mem_Un hσ l 1 (by simp)

theorem det_levEltO1 (g : GL (Fin m) K) :
    ((levEltO σ m g 1 : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K).det =
      nuG σ g := by
  rw [det_levEltO]; simp [nuG]

theorem leviFactorO_of_data_swap (hσ : ∀ x, σ (σ x) = x) (e0 : Fin m)
    (a l R R' D1 D2 : GL (Fin m) K) (mu : K) (hmu : mu ≠ 0)
    (hD1 : R * a⁻¹ * R⁻¹ = D1) (hD2 : R' * (a⁻¹ * l) * R'⁻¹ = D2)
    (h1 : (D1 : Matrix (Fin m) (Fin m) K) * P0 K e0 = mu⁻¹ • P0 K e0)
    (h1' : P0 K e0 * (D1 : Matrix (Fin m) (Fin m) K) = mu⁻¹ • P0 K e0)
    (hD21 : (D2 : Matrix (Fin m) (Fin m) K) = D1 + (σ mu - mu⁻¹) • P0 K e0)
    (ha : (a : Matrix (Fin m) (Fin m) K).det = σ (a : Matrix (Fin m) (Fin m) K).det)
    (hH90 : ∀ ε : K, ε * σ ε = 1 → ∃ t : K, t ≠ 0 ∧ t = ε * σ t)
    (hU : ∀ X : Matrix (Fin m) (Fin m) K,
      (a : Matrix (Fin m) (Fin m) K) * X * (Jm K m * adjM σ (a : Matrix (Fin m) (Fin m) K) * Jm K m) = X →
      X = 0)
    (hV : ∀ Y : Matrix (Fin m) (Fin m) K,
      (Jm K m * adjM σ (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) * Jm K m) * Y *
        (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Y → Y = 0)
    (ha1 : ((a : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0)
    (hb1 : (((a⁻¹ * l : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) - 1).det ≠ 0) :
    LeviFactor (SUn σ (m + 1 + m)) (radUO σ m) (radVO σ m) (levEltO σ m l 1) := by
  have hn1 := nuG_ne_zero (σ := σ) R'
  have hn2 := nuG_ne_zero (σ := σ) R
  obtain ⟨t, ht0, ht⟩ := hH90 (-(nuG σ R' / nuG σ R)) (by
    have e1 := nuG_mul_sigma hσ R'
    have e2 := nuG_mul_sigma hσ R
    have hs2 : σ (nuG σ R) ≠ 0 := by rw [map_ne_zero]; exact hn2
    have hs1 : σ (nuG σ R') ≠ 0 := by rw [map_ne_zero]; exact hn1
    rw [map_neg, map_div₀]
    field_simp
    linear_combination e1 - e2)
  have hq1 : (1 + (t - 1) • P0 K e0) * (1 + (t⁻¹ - 1) • P0 K e0) = 1 := by
    rw [proj_mul _ (P0_mul_P0 e0)]
    have : (t - 1) + (t⁻¹ - 1) + (t - 1) * (t⁻¹ - 1) = 0 := by field_simp; ring
    rw [this]; simp
  have hq2 : (1 + (t⁻¹ - 1) • P0 K e0) * (1 + (t - 1) • P0 K e0) = 1 := by
    rw [proj_mul _ (P0_mul_P0 e0)]
    have : (t⁻¹ - 1) + (t - 1) + (t⁻¹ - 1) * (t - 1) = 0 := by field_simp; ring
    rw [this]; simp
  let Δ : GL (Fin m) K := glOf _ _ hq1 hq2
  have hΔ : (Δ : Matrix (Fin m) (Fin m) K) = 1 + (t - 1) • P0 K e0 := rfl
  have hΔdet : (Δ : Matrix (Fin m) (Fin m) K).det = t := by
    rw [hΔ, P0, det_one_add_vmv]; simp
  have hD2P : (D2 : Matrix (Fin m) (Fin m) K) * P0 K e0 = σ mu • P0 K e0 ∧
      P0 K e0 * (D2 : Matrix (Fin m) (Fin m) K) = σ mu • P0 K e0 := by
    rw [hD21]
    constructor
    · rw [add_mul, Matrix.smul_mul, h1, P0_mul_P0, ← add_smul]; congr 1; ring
    · rw [mul_add, Matrix.mul_smul, h1', P0_mul_P0, ← add_smul]; congr 1; ring
  have hcomm : Δ * D2 = D2 * Δ := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hΔ]
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      hD2P.1, hD2P.2]
  have hSg : SgO e0 * levEltO σ m D1 1 * (SgO e0)⁻¹ = levEltO σ m D2 1 := by
    apply Units.ext
    apply (rrO K m).injective
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, SgO_inv, rr_SgO, rrO_levEltO, rrO_levEltO]
    exact swap_conj_levBlkO_P0 hσ e0 D1 D2 mu hmu h1 h1' hD21
  have hX : levEltO σ m R 1 * (levEltO σ m a 1)⁻¹ * (levEltO σ m R 1)⁻¹ = levEltO σ m D1 1 := by
    rw [← hD1, levEltO_mul1, levEltO_mul1, levEltO_inv_one, levEltO_inv_one]
  have hΔc : levEltO σ m Δ 1 * levEltO σ m D2 1 * (levEltO σ m Δ 1)⁻¹ = levEltO σ m D2 1 := by
    rw [levEltO_inv_one, ← levEltO_mul1, ← levEltO_mul1]
    congr 1
    rw [hcomm]; group
  have hY : (levEltO σ m R' 1)⁻¹ * levEltO σ m D2 1 * levEltO σ m R' 1 = (levEltO σ m a 1)⁻¹ * levEltO σ m l 1 := by
    rw [levEltO_inv_one, levEltO_inv_one, ← levEltO_mul1, ← levEltO_mul1, ← levEltO_mul1]
    congr 1
    rw [← hD2]; group
  let k : GL (Fin (m + 1 + m)) K :=
    (levEltO σ m R' 1)⁻¹ * levEltO σ m Δ 1 * SgO e0 * levEltO σ m R 1
  have hconj : k * (levEltO σ m a 1)⁻¹ * k⁻¹ = (levEltO σ m a 1)⁻¹ * levEltO σ m l 1 := by
    have e1 : k * (levEltO σ m a 1)⁻¹ * k⁻¹ = (levEltO σ m R' 1)⁻¹ * (levEltO σ m Δ 1 *
        (SgO e0 * (levEltO σ m R 1 * (levEltO σ m a 1)⁻¹ * (levEltO σ m R 1)⁻¹) * (SgO e0)⁻¹) *
        (levEltO σ m Δ 1)⁻¹) * levEltO σ m R' 1 := by
      simp only [k]; group
    rw [e1, hX, hSg, hΔc, hY]
  have hk : k ∈ SUn σ (m + 1 + m) := by
    refine ⟨?_, ?_⟩
    · exact (Un σ (m + 1 + m)).mul_mem ((Un σ (m + 1 + m)).mul_mem ((Un σ (m + 1 + m)).mul_mem
        ((Un σ (m + 1 + m)).inv_mem (levEltO_mem_Un' hσ R')) (levEltO_mem_Un' hσ Δ)) (SgO_mem_Un hσ e0))
        (levEltO_mem_Un' hσ R)
    · show ((k : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K).det = 1
      have hs : σ t ≠ 0 := by rw [map_ne_zero]; exact ht0
      have hνΔ : nuG σ Δ = -(nuG σ R' / nuG σ R) := by
        rw [nuG, hΔdet]
        calc t * (σ t)⁻¹ = (-(nuG σ R' / nuG σ R) * σ t) * (σ t)⁻¹ := by rw [← ht]
          _ = _ := mul_inv_cancel_right₀ hs _
      simp only [k, Units.val_mul, Matrix.det_mul, det_GL_inv, det_levEltO1, det_SgO, hνΔ]
      field_simp
  exact leviFactorO_of_k_det hσ a l k ha hk hconj hU hV ha1 hb1

end CFSG.LeanEval.Ore.SUn.Cell
