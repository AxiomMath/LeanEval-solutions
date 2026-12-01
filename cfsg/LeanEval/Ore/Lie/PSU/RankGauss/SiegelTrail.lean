module

public import LeanEval.Ore.Lie.PSU.RankGauss.LeviDecomp
public import LeanEval.Ore.Lie.PSU.RankGauss.Reindex

/-!
# SU₆ Siegel cell, tower (S2): trailing blocks of `dB 1 M 1 · X · Z`

For `g = dB 1 M 1 * X * Z` with `X` of the shape `blk3 1 a b 0 1 c 0 0 1` and `Z` of the shape
`blk3 1 0 0 p 1 0 s t 1`, the trailing block of `g` on `{mid tail} ∪ {last}` has the same determinant
as the trailing block of `M` (Schur complement with respect to the pivot `g_{last,last} = 1`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] {k : ℕ}

/-- upper radical shape -/
@[expose] def UShape (X : Matrix (Ix k) (Ix k) K) : Prop :=
  ∃ (a : Fin k → K) (b : K) (c : Fin k → K), X = blk3 1 a b 0 1 c 0 0 1

/-- lower radical shape -/
@[expose] def LShape (Z : Matrix (Ix k) (Ix k) K) : Prop :=
  ∃ (p : Fin k → K) (s : K) (t : Fin k → K), Z = blk3 1 0 0 p 1 0 s t 1

theorem prod_entries (M : Matrix (Fin k) (Fin k) K) (a : Fin k → K) (b : K) (c : Fin k → K)
    (p : Fin k → K) (s : K) (t : Fin k → K) :
    dB 1 M 1 * blk3 1 a b 0 1 c 0 0 1 * blk3 1 0 0 p 1 0 s t 1 =
      blk3 (1 + a ⬝ᵥ p + b * s) (fun j => a j + b * t j) b
        (fun i => (M *ᵥ p) i + (M *ᵥ c) i * s) (M + Matrix.vecMulVec (M *ᵥ c) t) (M *ᵥ c) s t 1 := by
  unfold dB
  rw [blk3_mul, blk3_mul]
  refine blk3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · funext j; simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
  · simp
  · funext i; simp [Matrix.mulVec, dotProduct]
  · ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply]
  · funext i; simp [Matrix.mulVec, dotProduct]
  · simp
  · funext j; simp [Matrix.vecMul, dotProduct]
  · simp

/-- **Trailing-block determinant.**  Pivot `g_{last,last} = 1` reduces the trailing block of
`dB 1 M 1 * X * Z` to the trailing block of `M`. -/
theorem trail_det {r : ℕ} (σ' : Fin r → Fin k) (τ : Fin r ⊕ Unit → Ix k)
    (h1 : ∀ j, τ (Sum.inl j) = Sum.inr (Sum.inl (σ' j))) (h2 : τ (Sum.inr ()) = Sum.inr (Sum.inr ()))
    (M : Matrix (Fin k) (Fin k) K) {X Z : Matrix (Ix k) (Ix k) K} (hX : UShape X) (hZ : LShape Z) :
    ((dB 1 M 1 * X * Z).submatrix τ τ).det = (M.submatrix σ' σ').det := by
  obtain ⟨a, b, c, rfl⟩ := hX
  obtain ⟨p, s, t, rfl⟩ := hZ
  rw [prod_entries]
  have key : (blk3 (1 + a ⬝ᵥ p + b * s) (fun j => a j + b * t j) b
        (fun i => (M *ᵥ p) i + (M *ᵥ c) i * s) (M + Matrix.vecMulVec (M *ᵥ c) t) (M *ᵥ c) s t
        (1 : K)).submatrix τ τ =
      Matrix.fromBlocks (M.submatrix σ' σ' + (Matrix.of fun j (_ : Unit) => (M *ᵥ c) (σ' j)) *
          (Matrix.of fun (_ : Unit) j => t (σ' j)))
        (Matrix.of fun j (_ : Unit) => (M *ᵥ c) (σ' j)) (Matrix.of fun (_ : Unit) j => t (σ' j)) 1 := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩ <;>
      simp [Matrix.submatrix_apply, h1, h2, blk3, Matrix.fromBlocks, Matrix.vecMulVec_apply,
        Matrix.mul_apply]
  rw [key]
  haveI : Invertible (1 : Matrix Unit Unit K) := invertibleOne
  rw [Matrix.det_fromBlocks₂₂]
  simp

/-- trailing `r × r` block of an `n × n` matrix -/
@[expose] def tb (n r : ℕ) (h : r ≤ n) (g : Matrix (Fin n) (Fin n) K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j => g ⟨n - r + i, by omega⟩ ⟨n - r + j, by omega⟩

/-- `Fin r ⊕ Unit ≃ Fin (r+1)` -/
@[expose] def e0 (r : ℕ) : Fin r ⊕ Unit ≃ Fin (r + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin r)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

theorem e0_inl (r : ℕ) (j : Fin r) : ((e0 r (Sum.inl j) : Fin (r + 1)) : ℕ) = j := by
  simp [e0]

theorem e0_inr (r : ℕ) : ((e0 r (Sum.inr ()) : Fin (r + 1)) : ℕ) = r := by
  simp [e0]

/-- **KT.**  The pivot `g_{last,last} = 1` reduces trailing blocks of `g` to trailing blocks of `M`. -/
theorem tb_det_levi (r : ℕ) (hr : r ≤ k) (g : Matrix (Fin (k + 2)) (Fin (k + 2)) K)
    (M : Matrix (Fin k) (Fin k) K) {X Z : Matrix (Ix k) (Ix k) K} (hX : UShape X) (hZ : LShape Z)
    (hg : rx k g = dB 1 M 1 * X * Z) :
    (tb (k + 2) (r + 1) (by omega) g).det = (tb k r hr M).det := by
  let τ' : Fin (r + 1) → Ix k := fun i => ixE k ⟨k + 2 - (r + 1) + i, by omega⟩
  have e1 : tb (k + 2) (r + 1) (by omega) g = (rx k g).submatrix τ' τ' := by
    ext i j
    simp only [tb, Matrix.of_apply, Matrix.submatrix_apply, rx_apply, τ', Equiv.symm_apply_apply]
  have e2 : (rx k g).submatrix τ' τ' = ((rx k g).submatrix (τ' ∘ e0 r) (τ' ∘ e0 r)).submatrix
      (e0 r).symm (e0 r).symm := by
    ext i j; simp [Matrix.submatrix_apply]
  rw [e1, e2, Matrix.det_submatrix_equiv_self, hg]
  have := trail_det (r := r) (fun j : Fin r => (⟨k - r + j, by omega⟩ : Fin k)) (τ' ∘ e0 r)
    (fun j => ?_) ?_ M hX hZ
  · rw [this]; rfl
  · rename_i j
    have hj := j.isLt
    have hv := e0_inl r j
    simp only [Function.comp, τ', ixE, Equiv.coe_fn_mk]
    rw [dif_neg (by omega), dif_neg (by omega)]
    simp only [hv]
    congr 2
    ext; simp only []; omega
  · have hv := e0_inr r
    simp only [Function.comp, τ', ixE, Equiv.coe_fn_mk]
    rw [dif_neg (by omega), dif_pos (by omega)]

end CFSG.LeanEval.Ore.SUn
