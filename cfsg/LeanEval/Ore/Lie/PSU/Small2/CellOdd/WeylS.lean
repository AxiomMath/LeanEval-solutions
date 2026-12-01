module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Ldu

/-!
# The Weyl element `s` swapping `W` and `W'` (odd `n`), in `rrO` coordinates
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

/-- `s = [[0,0,J],[0,ε,0],[J,0,0]]` -/
@[expose] def sB (m : ℕ) (ε : K) : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) K :=
  fromBlocks (fromBlocks 0 0 0 (sc ε)) (fromRows (Jm K m) 0) (fromCols (Jm K m) 0) 0

theorem sB_mul_self {ε : K} (hε : ε * ε = 1) : sB m ε * sB m ε = 1 := by
  have hJ := Jm_mul_Jm (K := K) m
  have h1 : (fromRows (Jm K m) 0 : Matrix (Fin m ⊕ Fin 1) (Fin m) K) *
      (fromCols (Jm K m) 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) =
      fromBlocks (Jm K m * Jm K m) 0 0 (0 : Matrix (Fin 1) (Fin 1) K) := by
    rw [fromRows_mul_fromCols']; simp
  have h2 : (fromCols (Jm K m) 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) *
      (fromRows (Jm K m) 0 : Matrix (Fin m ⊕ Fin 1) (Fin m) K) = Jm K m * Jm K m := by
    rw [fromCols_mul_fromRows'']; simp
  have h3 : (fromBlocks 0 0 0 (sc ε) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      (fromRows (Jm K m) (0 : Matrix (Fin 1) (Fin m) K)) = 0 := by
    rw [fB_fromRows']; ext (i | i) j <;> simp
  have h4 : (fromCols (Jm K m) 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) *
      (fromBlocks 0 0 0 (sc ε) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) = 0 := by
    rw [fromCols_fB']; ext i (j | j) <;> simp
  simp only [sB, fromBlocks_multiply, h1, h2, h3, h4, hJ, sc_mul, hε]
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [Matrix.one_apply, fromBlocks, sc]

theorem adjM_sB (ε : K) : adjM σ (sB m ε) = sB m (σ ε) := by
  simp only [sB, adjM_fromBlocks, adjM_fromRows, adjM_fromCols, adjM_Jm, adjM_zero, adj_sc]

theorem sB_unitary {ε : K} (hε : ε * σ ε = 1) :
    adjM σ (sB m ε) * Jo σ (Qo K (Fin m)) (Xo (Jm K m)) * sB m ε =
      Jo σ (Qo K (Fin m)) (Xo (Jm K m)) := by
  have hJ := Jm_mul_Jm (K := K) m
  have hXo : adjM σ (Xo (Jm K m)) = fromCols (Jm K m) 0 := by
    rw [Xo, adjM_fromRows, adjM_Jm, adjM_zero]
  have hRC : (fromRows (Jm K m) 0 : Matrix (Fin m ⊕ Fin 1) (Fin m) K) *
      (fromCols (Jm K m) 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) =
      fromBlocks (Jm K m * Jm K m) 0 0 (0 : Matrix (Fin 1) (Fin 1) K) := by
    rw [fromRows_mul_fromCols']; simp
  have hCR : (fromCols (Jm K m) 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) *
      (fromRows (Jm K m) 0 : Matrix (Fin m ⊕ Fin 1) (Fin m) K) = Jm K m * Jm K m := by
    rw [fromCols_mul_fromRows'']; simp
  have hMR : ∀ e : K, (fromBlocks 0 0 0 (sc e) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      (fromRows (Jm K m) (0 : Matrix (Fin 1) (Fin m) K)) = 0 := by
    intro e; rw [fB_fromRows']; ext (i | i) j <;> simp
  have hCM : ∀ e : K, (fromCols (Jm K m) 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) *
      (fromBlocks 0 0 0 (sc e) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) = 0 := by
    intro e; rw [fromCols_fB']; ext i (j | j) <;> simp
  have hMM : ∀ e e' : K, (fromBlocks 0 0 0 (sc e) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      fromBlocks 0 0 0 (sc e') = fromBlocks 0 0 0 (sc (e * e')) := by
    intro e e'; simp [fromBlocks_multiply, sc_mul]
  have hdiagR : ∀ e : K, (fromBlocks 1 0 0 (sc e) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      fromRows (Jm K m) (0 : Matrix (Fin 1) (Fin m) K) = fromRows (Jm K m) 0 := by
    intro e; rw [fB_fromRows']; ext (i | i) j <;> simp
  have hMN : ∀ e : K, (fromBlocks 0 0 0 (sc e) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      fromBlocks 0 0 0 1 = fromBlocks 0 0 0 (sc e) := by
    intro e; simp [fromBlocks_multiply, sc]
  have hCN : (fromCols (Jm K m) 0 : Matrix (Fin m) (Fin m ⊕ Fin 1) K) *
      (fromBlocks 0 0 0 1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) = 0 := by
    rw [fromCols_fB']; ext i (j | j) <;> simp
  have key1 : sB m (σ ε) * Jo σ (Qo K (Fin m)) (Xo (Jm K m)) =
      fromBlocks (fromBlocks 1 0 0 (sc (σ ε))) 0 0 1 := by
    rw [sB, Jo, hXo, Xo, Qo, fromBlocks_multiply, hMN, hRC, hCR, hJ, hMR, hCN]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · ext (i | i) (j | j) <;> simp [fromBlocks, Matrix.one_apply, sc]
  rw [adjM_sB, key1]
  have hε' : σ ε * ε = 1 := by rw [mul_comm]; exact hε
  have hdd : (fromBlocks 1 0 0 (sc (σ ε)) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      fromBlocks 0 0 0 (sc ε) = fromBlocks 0 0 0 1 := by
    simp [fromBlocks_multiply, sc_mul, hε', sc_one]
  simp only [Jo, hXo, Xo, Qo, sB, fromBlocks_multiply, hdd, hdiagR, Matrix.zero_mul, Matrix.one_mul,
    add_zero, zero_add, Matrix.mul_zero, adjM_fromRows, adjM_Jm, adjM_zero]

theorem sB_eq_mul (ε : K) :
    sB m ε = sB m 1 * fromBlocks (fromBlocks 1 0 0 (sc ε) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K)
      0 0 1 := by
  simp only [sB, fromBlocks_multiply]
  have h1 : (fromBlocks 0 0 0 (sc 1) : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) K) *
      fromBlocks 1 0 0 (sc ε) = fromBlocks 0 0 0 (sc ε) := by
    simp [fromBlocks_multiply, sc_mul]
  have h2 : (fromRows (Jm K m) (0 : Matrix (Fin 1) (Fin m) K)) = fromRows (Jm K m) 0 := rfl
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks, Matrix.fromRows, Matrix.fromCols, sc,
      Matrix.one_apply]

theorem det_sB (ε : K) : (sB m ε).det = ε * (sB m 1).det := by
  rw [sB_eq_mul ε, Matrix.det_mul, mul_comm]
  congr 1
  rw [det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]
  simp [sc]

theorem exists_weyl (hσ : ∀ x, σ (σ x) = x) :
    ∃ (s : GL (Fin (m + 1 + m)) K) (ε : K), s ∈ SUn σ (m + 1 + m) ∧ ε * ε = 1 ∧
      rrO K m (s : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = sB m ε ∧
      rrO K m ((s⁻¹ : GL (Fin (m + 1 + m)) K) : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) =
        sB m ε := by
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (sB m (1 : K)).det := ⟨_, rfl⟩
  have hsq : ε * ε = 1 := by
    have := sB_mul_self (m := m) (ε := (1 : K)) (by norm_num)
    have h := congrArg Matrix.det this
    rw [Matrix.det_mul, Matrix.det_one] at h
    rw [hε]; exact h
  have hεσ : ε * σ ε = 1 := by
    have : ε = 1 ∨ ε = -1 := by
      have h2 : (ε - 1) * (ε + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 h2 with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases this with h | h <;> rw [h] <;> simp
  have h1 : sB m ε * sB m ε = 1 := sB_mul_self hsq
  set s : GL (Fin (m + 1 + m)) K := glOfBlkO m (sB m ε) (sB m ε) h1 h1 with hs
  have hrr : rrO K m (s : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) = sB m ε :=
    rrO_glOfBlkO _ _ _ _
  refine ⟨s, ε, ⟨(memO_Un_iff s).2 (by rw [hrr]; exact sB_unitary hεσ), ?_⟩, hsq, hrr,
    rrO_inv s _ hrr _ h1⟩
  rw [← det_rrO s, hrr, det_sB, ← hε, hsq]

end CFSG.LeanEval.Ore.SUn.Cell
