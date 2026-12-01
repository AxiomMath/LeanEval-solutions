module

public import LeanEval.Ore.Lie.PSU.RankGauss.Frame
public import LeanEval.Ore.Lie.PSU.RankGauss.Exist

/-!
# Piece C3: unitary elements with `rank (g - 1) = 1` in characteristic 2 are transvections

If `K` has characteristic 2, `σ x = x²` and `g ∈ SU_n(K)` has `rank (g - 1) = 1`, then there is an
isotropic `u ≠ 0` with `g x = x + h(u, x) u` for all `x`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Q2T

open Matrix

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {n : ℕ}

theorem exists_vecMulVec_of_rank_one (N : Matrix (Fin n) (Fin n) K) (h : N.rank = 1) :
    ∃ u w : Fin n → K, u ≠ 0 ∧ w ≠ 0 ∧ N = vecMulVec u w := by
  have h' := h
  unfold Matrix.rank at h
  obtain ⟨⟨u, hu⟩, hne, hall⟩ := finrank_eq_one_iff'.1 h
  choose c hc using fun j => hall ⟨N *ᵥ Pi.single j 1, LinearMap.mem_range_self _ _⟩
  have hN : N = vecMulVec u c := by
    ext i j
    have := congrArg (fun z : ↥(LinearMap.range N.mulVecLin) => (z : Fin n → K) i) (hc j)
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mulVec_single_one] at this
    simp only [Matrix.col_apply, vecMulVec_apply] at this ⊢
    rw [← this]; ring
  have hu0 : u ≠ 0 := by
    rintro rfl; exact hne rfl
  have hc0 : c ≠ 0 := by
    rintro rfl
    have : N = 0 := by rw [hN]; ext i j; simp
    rw [this] at h'; simp at h'
  exact ⟨u, c, hu0, hc0, hN⟩

variable (hσσ : ∀ x, σ (σ x) = x) (hσ : ∀ x, σ x = x ^ 2) (h2 : (2 : K) = 0)

include hσσ hσ h2 in
theorem transv_of_rank_one {g : GL (Fin n) K} (hg : g ∈ SUn σ n)
    (hr : ((g : Matrix (Fin n) (Fin n) K) - 1).rank = 1) :
    ∃ u : Fin n → K, u ≠ 0 ∧ hf σ u u = 0 ∧
      ∀ x, (g : Matrix (Fin n) (Fin n) K) *ᵥ x = x + hf σ u x • u := by
  obtain ⟨u, w, hu0, hw0, hN⟩ := exists_vecMulVec_of_rank_one _ hr
  have hgx : ∀ x, (g : Matrix (Fin n) (Fin n) K) *ᵥ x = x + (w ⬝ᵥ x) • u := by
    intro x
    have : (g : Matrix (Fin n) (Fin n) K) = 1 + vecMulVec u w := by rw [← hN]; abel
    rw [this, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
    simp
  have E1 : ∀ x y, (w ⬝ᵥ y) * hf σ x u + σ (w ⬝ᵥ x) * hf σ u y +
      σ (w ⬝ᵥ x) * (w ⬝ᵥ y) * hf σ u u = 0 := by
    intro x y
    have h := hf_Un σ hg.1 x y
    rw [hgx x, hgx y] at h
    simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right] at h
    linear_combination h
  -- a vector with `w ⬝ x₀ = 1`
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hw0 (funext hcon)
  have hx0 : w ⬝ᵥ (Pi.single i (w i)⁻¹ : Fin n → K) = 1 := by
    rw [dotProduct_single]; exact mul_inv_cancel₀ hi
  set x0 : Fin n → K := Pi.single i (w i)⁻¹
  have Eμ : ∀ y, hf σ u y = -(hf σ x0 u + hf σ u u) * (w ⬝ᵥ y) := by
    intro y
    have := E1 x0 y
    rw [hx0, map_one] at this
    linear_combination this
  set μ := -(hf σ x0 u + hf σ u u)
  have hμ : μ ≠ 0 := by
    intro h0
    apply hu0
    apply hf_nondeg σ
    intro y; rw [Eμ, h0, zero_mul]
  -- `det = 1` forces `w ⬝ u = 0`
  have hwu : w ⬝ᵥ u = 0 := by
    have hd := hg.2
    have : (g : Matrix (Fin n) (Fin n) K) = 1 + vecMulVec u w := by rw [← hN]; abel
    rw [this, vecMulVec_eq (Fin 1), Matrix.det_one_add_replicateCol_mul_replicateRow] at hd
    linear_combination hd
  have huu : hf σ u u = 0 := by rw [Eμ, hwu, mul_zero]
  obtain ⟨s, hs⟩ := exists_partner σ hσσ hu0
  have hus : hf σ u s = 1 := by rw [hf_comm σ hσσ s u, hs, map_one]
  have E2 := E1 s s
  have hwy : ∀ y, w ⬝ᵥ y = μ⁻¹ * hf σ u y := by intro y; rw [Eμ y]; field_simp
  have hν : μ⁻¹ + σ μ⁻¹ = 0 := by
    have := E1 s s
    rw [hwy s, hus, hs, huu] at this
    simp only [map_mul, map_one, mul_one, mul_zero, add_zero] at this
    exact this
  have hν1 : μ⁻¹ = 1 := by
    rw [hσ] at hν
    have : μ⁻¹ * (μ⁻¹ + 1) = 0 := by linear_combination hν
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (inv_ne_zero hμ)
    · linear_combination h - h2
  refine ⟨u, hu0, huu, fun x => ?_⟩
  rw [hgx, hwy, hν1, one_mul]

end CFSG.LeanEval.Ore.SUn.Q2T
