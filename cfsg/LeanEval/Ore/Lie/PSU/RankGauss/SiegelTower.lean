module

public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelSu2
public import LeanEval.Ore.Lie.PSU.RankGauss.SiegelCell
public import LeanEval.Ore.Lie.PSU.RankGauss.Step
public import LeanEval.Ore.Lie.PSU.RankGauss.LeviConcrete

/-!
# SU₆ Siegel cell, tower (S2): invertible trailing `3 × 3` block

For every `A ∈ SU₆(q²)` (`q ≥ 3`, char 2) some unitary conjugate has invertible trailing `3 × 3` block
(three pivots at the coordinates 6, 5, 4: `step_one`, `levi_decomp`, the `SU₂` core), and then
conjugating by `J₆` gives invertible `blkA`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [Finite K] [CharP K 2] {q : ℕ} (σ : K →+* K)
  (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2)

theorem det_tb_scalar {n r : ℕ} (h : r ≤ n) (μ : K) :
    (tb n r h (μ • (1 : Matrix (Fin n) (Fin n) K))).det = μ ^ r := by
  have : tb n r h (μ • (1 : Matrix (Fin n) (Fin n) K)) = μ • (1 : Matrix (Fin r) (Fin r) K) := by
    ext i j
    simp only [tb, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.mk.injEq]
    by_cases hij : i = j
    · subst hij; simp
    · have : ¬ ((n - r + (i : ℕ)) = n - r + (j : ℕ)) := fun h => hij (Fin.ext (by omega))
      have hn : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [hij, hn]
  rw [this, Matrix.det_smul, Matrix.det_one]; simp

include hσ hσσ hK in
/-- **Three pivots.**  Some unitary conjugate of `A ∈ SU₆` has invertible trailing `3 × 3` block. -/
theorem tower_pivots (hq : 3 ≤ q) {A : GL (Fin 6) K} (hA : A ∈ SUn σ 6) :
    ∃ c ∈ Un σ 6, ((tb 6 3 (by norm_num) ((c * A * c⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K)).det ≠ 0) := by
  classical
  by_cases hs : IsScalar A
  · obtain ⟨μ, hμ⟩ := hs
    refine ⟨1, (Un σ 6).one_mem, ?_⟩
    have hμ0 : μ ≠ 0 := by
      intro h0
      have := hA.2
      rw [hμ, h0, zero_smul] at this
      simp at this
    simp only [one_mul, inv_one, mul_one]
    rw [hμ, det_tb_scalar]
    exact pow_ne_zero _ hμ0
  · -- pivot 6
    obtain ⟨c1, hc1, hc1g⟩ := step_one σ hσ hσσ hK hq (n := 6) (by norm_num) hA hs
    have hg1 : c1 * A * c1⁻¹ ∈ SUn σ 6 := Un_normalizes_SUn σ 6 hc1 hA
    set g1 := c1 * A * c1⁻¹ with hg1def
    have h33 : (g1 : Matrix (Fin (4 + 2)) (Fin (4 + 2)) K) (Fin.last (4 + 1)) (Fin.last (4 + 1)) = 1 := by
      exact hc1g
    obtain ⟨M, hM, X, Z, hX, hZ, hgd⟩ := decomp_shape (k := 4) hσσ hg1 h33
    by_cases hMs : IsScalar M
    · obtain ⟨μ, hμ⟩ := hMs
      refine ⟨c1, hc1, ?_⟩
      have hμ0 : μ ≠ 0 := by
        intro h0
        have := hM.2
        rw [hμ, h0, zero_smul] at this
        simp at this
      have := tb_det_levi (k := 4) 2 (by norm_num) (g1 : Matrix (Fin 6) (Fin 6) K)
        (M : Matrix (Fin 4) (Fin 4) K) hX hZ hgd
      rw [hμ, det_tb_scalar] at this
      exact fun h => pow_ne_zero 2 hμ0 (by rw [← this]; exact h)
    · -- pivot 5
      obtain ⟨c2, hc2, hc2M⟩ := step_one σ hσ hσσ hK hq (n := 4) (by norm_num) hM hMs
      obtain ⟨c', hc', X', Z', hX', hZ', hg2⟩ := conj_decomp hσσ hX hZ hgd c2 hc2
      have hM2 : c2 * M * c2⁻¹ ∈ SUn σ 4 := Un_normalizes_SUn σ 4 hc2 hM
      have h33' : ((c2 * M * c2⁻¹ : GL (Fin 4) K) : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K)
          (Fin.last (2 + 1)) (Fin.last (2 + 1)) = 1 := by
        exact hc2M
      obtain ⟨M3, hM3, X2, Z2, hX2, hZ2, hM2d⟩ := decomp_shape (k := 2) hσσ hM2 h33'
      -- pivot 4
      obtain ⟨c3, hc3, hc3ne⟩ := su2_last_ne_zero σ hM3
      obtain ⟨c3', hc3', X3, Z3, hX3, hZ3, hM2'⟩ := conj_decomp hσσ hX2 hZ2 hM2d c3 hc3
      obtain ⟨c'', hc'', X4, Z4, hX4, hZ4, hg3⟩ := conj_decomp hσσ hX' hZ' hg2 c3' hc3'
      refine ⟨c'' * c' * c1, (Un σ 6).mul_mem ((Un σ 6).mul_mem hc'' hc') hc1, ?_⟩
      have e : c'' * c' * c1 * A * (c'' * c' * c1)⁻¹ = c'' * (c' * g1 * c'⁻¹) * c''⁻¹ := by
        rw [hg1def]; group
      rw [e]
      have h1 := tb_det_levi (k := 4) 2 (by norm_num) _ _ hX4 hZ4 hg3
      have h2 := tb_det_levi (k := 2) 1 (by norm_num) _ _ hX3 hZ3 hM2'
      rw [h1]
      have h3 : (tb 4 2 (by norm_num) ((c3' * (c2 * M * c2⁻¹) * c3'⁻¹ : GL (Fin 4) K) :
          Matrix (Fin 4) (Fin 4) K)).det ≠ 0 := by
        rw [h2]
        have : (tb 2 1 (by norm_num) ((c3 * M3 * c3⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).det =
            ((c3 * M3 * c3⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 1 := by
          simp [tb, Matrix.det_unique]
        rw [this]; exact hc3ne
      exact h3

theorem JnG_mem_Un : (JnG 6 : GL (Fin 6) K) ∈ Un σ 6 := by
  show adjN σ (Jn 6 : Matrix (Fin 6) (Fin 6) K) * Jn 6 * Jn 6 = Jn 6
  rw [adjN_Jn, Jn_mul_self, Matrix.one_mul]

theorem blkA_JXJ (X : Matrix (Fin 6) (Fin 6) K) :
    blkA ((Jn 6 : Matrix (Fin 6) (Fin 6) K) * X * Jn 6) = J3 * blkD X * J3 := by
  conv_lhs => rw [← blocks6_eta X, Jn6_eq, blocks6_mul, blocks6_mul]
  simp [Matrix.mul_assoc]

theorem blkD_eq_tb (X : Matrix (Fin 6) (Fin 6) K) : blkD X = tb 6 3 (by norm_num) X := by
  ext i j
  simp only [blkD, tb, Matrix.of_apply]
  rfl

include hσ hσσ hK in
/-- **S2.**  Every `A ∈ SU₆(q²)` has a unitary conjugate with invertible top-left block. -/
theorem siegel_blkA_unit (hq : 3 ≤ q) {A : GL (Fin 6) K} (hA : A ∈ SUn σ 6) :
    ∃ c ∈ Un σ 6, IsUnit (blkA ((c * A * c⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K)) := by
  obtain ⟨c0, hc0, hdet⟩ := tower_pivots σ hσ hσσ hK hq hA
  refine ⟨JnG 6 * c0, (Un σ 6).mul_mem (JnG_mem_Un σ) hc0, ?_⟩
  have e : ((JnG 6 * c0 * A * (JnG 6 * c0)⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) =
      (Jn 6 : Matrix (Fin 6) (Fin 6) K) * ((c0 * A * c0⁻¹ : GL (Fin 6) K) : Matrix (Fin 6) (Fin 6) K) *
        Jn 6 := by
    have : JnG 6 * c0 * A * (JnG 6 * c0)⁻¹ = JnG 6 * (c0 * A * c0⁻¹) * JnG 6 := by
      rw [_root_.mul_inv_rev, JnG_inv]; group
    rw [this]; simp [JnG]
  rw [e, blkA_JXJ, Matrix.isUnit_iff_isUnit_det, det_J3_conj, blkD_eq_tb]
  exact isUnit_iff_ne_zero.2 hdet

end CFSG.LeanEval.Ore.SUn
