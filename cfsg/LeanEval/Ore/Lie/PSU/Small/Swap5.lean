module

public import LeanEval.Ore.Lie.PSU.Small.Swap4

/-!
# The swap lemma, final assembly
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem det_GL_inv {n : ℕ} (g : GL (Fin n) K) :
    ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).det = ((g : Matrix (Fin n) (Fin n) K).det)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]

theorem det_GL_ne_zero {n : ℕ} (g : GL (Fin n) K) : (g : Matrix (Fin n) (Fin n) K).det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det _ |>.1 g.isUnit).ne_zero

/-- the `Un`-determinant of a Levi element -/
@[expose] def nuG (σ : K →+* K) (g : GL (Fin m) K) : K :=
  (g : Matrix (Fin m) (Fin m) K).det * (σ (g : Matrix (Fin m) (Fin m) K).det)⁻¹

theorem nuG_ne_zero (g : GL (Fin m) K) : nuG σ g ≠ 0 := by
  have h := det_GL_ne_zero g
  have h' : σ (g : Matrix (Fin m) (Fin m) K).det ≠ 0 := by rw [map_ne_zero]; exact h
  simp [nuG, h, h']

theorem nuG_mul_sigma (hσ : ∀ x, σ (σ x) = x) (g : GL (Fin m) K) : nuG σ g * σ (nuG σ g) = 1 := by
  have h := det_GL_ne_zero g
  have h' : σ (g : Matrix (Fin m) (Fin m) K).det ≠ 0 := by rw [map_ne_zero]; exact h
  simp only [nuG, map_mul, map_inv₀, hσ]
  field_simp

theorem det_levElt' (g : GL (Fin m) K) :
    ((levElt σ m g : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K).det = nuG σ g :=
  det_levElt g

/-- **Swap lemma.**  If `a⁻¹` is `GL`-conjugate to `D₁`, `b = a⁻¹ l` is `GL`-conjugate to `D₂`,
where `D₁`, `D₂` split off the coordinate `e0` (eigenvalue `μ⁻¹` resp. `σ μ`) and agree elsewhere,
then `levElt l` has the Levi factorisation, with conjugator the hyperbolic transposition
`E_{e0} ↔ F_{rev e0}` (corrected by a diagonal Levi element to lie in `SU`). -/
theorem leviFactor_of_data_swap (hσ : ∀ x, σ (σ x) = x) (e0 : Fin m)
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
        (((a⁻¹ * l)⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = Y → Y = 0) :
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l) := by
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
  have hSg : Sg e0 * levElt σ m D1 * (Sg e0)⁻¹ = levElt σ m D2 := by
    apply Units.ext
    apply (rr K m).injective
    rw [Units.val_mul, Units.val_mul, map_mul, map_mul, Sg_inv, rr_Sg, rr_levElt, rr_levElt]
    exact swap_conj_levBlk_P0 hσ e0 D1 D2 mu hmu h1 h1' hD21
  have hX : levElt σ m R * (levElt σ m a)⁻¹ * (levElt σ m R)⁻¹ = levElt σ m D1 := by
    rw [← hD1, levElt_mul, levElt_mul, ← levElt_inv, ← levElt_inv]
  have hΔc : levElt σ m Δ * levElt σ m D2 * (levElt σ m Δ)⁻¹ = levElt σ m D2 := by
    rw [← levElt_inv, ← levElt_mul, ← levElt_mul]
    congr 1
    rw [hcomm]; group
  have hY : (levElt σ m R')⁻¹ * levElt σ m D2 * levElt σ m R' = (levElt σ m a)⁻¹ * levElt σ m l := by
    rw [← levElt_inv, ← levElt_mul, ← levElt_mul, ← levElt_inv, ← levElt_mul]
    congr 1
    rw [← hD2]; group
  let k : GL (Fin (m + m)) K :=
    (levElt σ m R')⁻¹ * levElt σ m Δ * Sg e0 * levElt σ m R
  have hconj : k * (levElt σ m a)⁻¹ * k⁻¹ = (levElt σ m a)⁻¹ * levElt σ m l := by
    have e1 : k * (levElt σ m a)⁻¹ * k⁻¹ = (levElt σ m R')⁻¹ * (levElt σ m Δ *
        (Sg e0 * (levElt σ m R * (levElt σ m a)⁻¹ * (levElt σ m R)⁻¹) * (Sg e0)⁻¹) *
        (levElt σ m Δ)⁻¹) * levElt σ m R' := by
      simp only [k]; group
    rw [e1, hX, hSg, hΔc, hY]
  have hk : k ∈ SUn σ (m + m) := by
    refine ⟨?_, ?_⟩
    · exact (Un σ (m + m)).mul_mem ((Un σ (m + m)).mul_mem ((Un σ (m + m)).mul_mem
        ((Un σ (m + m)).inv_mem (levElt_mem_Un hσ R')) (levElt_mem_Un hσ Δ)) (Sg_mem_Un hσ e0))
        (levElt_mem_Un hσ R)
    · show ((k : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K).det = 1
      have hs : σ t ≠ 0 := by rw [map_ne_zero]; exact ht0
      have hνΔ : nuG σ Δ = -(nuG σ R' / nuG σ R) := by
        rw [nuG, hΔdet]
        calc t * (σ t)⁻¹ = (-(nuG σ R' / nuG σ R) * σ t) * (σ t)⁻¹ := by rw [← ht]
          _ = _ := mul_inv_cancel_right₀ hs _
      simp only [k, Units.val_mul, Matrix.det_mul, det_GL_inv, det_levElt', det_Sg, hνΔ]
      field_simp
  exact leviFactor_of_k hσ a l k ha hk hconj hU hV

end CFSG.LeanEval.Ore.SUn.Cell
