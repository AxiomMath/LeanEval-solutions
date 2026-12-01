module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicPartition
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.DyadicSeries

open Complex DyadicPartition

/-- A nonnegative partition of unity preserves absolute summability after refinement. -/
theorem summable_partition {ι κ : Type*} (a : ι → ℂ) (ha : Summable (fun i => ‖a i‖))
    (w : ι → κ → ℝ) (hw : ∀ i k, 0 ≤ w i k)
    (hws : ∀ i, Summable (w i)) (hw1 : ∀ i, ∑' k, w i k = 1) :
    Summable (fun v : ι × κ => ‖w v.1 v.2 • a v.1‖) := by
  have hn (v : ι × κ) : ‖w v.1 v.2 • a v.1‖ = w v.1 v.2 * ‖a v.1‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw v.1 v.2)]
  simp_rw [hn]
  apply (summable_prod_of_nonneg (f := fun v : ι × κ => w v.1 v.2 * ‖a v.1‖)
    (fun v => mul_nonneg (hw v.1 v.2) (norm_nonneg _))).mpr
  refine ⟨fun i => (hws i).mul_right (‖a i‖), ?_⟩
  have he (i : ι) : (∑' k, w i k * ‖a i‖) = ‖a i‖ := by
    rw [tsum_mul_right, hw1 i, one_mul]
  simpa only [he] using ha

/-- Every refined block is absolutely summable. -/
theorem summable_partition_block {ι κ : Type*} (a : ι → ℂ) (ha : Summable (fun i => ‖a i‖))
    (w : ι → κ → ℝ) (hw : ∀ i k, 0 ≤ w i k)
    (hws : ∀ i, Summable (w i)) (hw1 : ∀ i, ∑' k, w i k = 1) (k : κ) :
    Summable (fun i => ‖w i k • a i‖) :=
  (summable_partition a ha w hw hws hw1).prod_symm.prod_factor k

/-- Exact reordering from the original absolutely convergent series to its partitioned blocks. -/
theorem tsum_partition {ι κ : Type*} (a : ι → ℂ) (ha : Summable (fun i => ‖a i‖))
    (w : ι → κ → ℝ) (hw : ∀ i k, 0 ≤ w i k)
    (hws : ∀ i, Summable (w i)) (hw1 : ∀ i, ∑' k, w i k = 1) :
    (∑' i, a i) = ∑' k, ∑' i, w i k • a i := by
  have hsum := (summable_partition a ha w hw hws hw1).of_norm
  calc
    _ = ∑' i, ∑' k, w i k • a i := by
      apply tsum_congr
      intro i
      rw [(hws i).tsum_smul_const, hw1, one_smul]
    _ = _ := hsum.tsum_comm.symm

/-- Refinement preserves the total sum of absolute values exactly. -/
theorem tsum_norm_partition {ι κ : Type*} (a : ι → ℂ) (ha : Summable (fun i => ‖a i‖))
    (w : ι → κ → ℝ) (hw : ∀ i k, 0 ≤ w i k)
    (hws : ∀ i, Summable (w i)) (hw1 : ∀ i, ∑' k, w i k = 1) :
    (∑' k, ∑' i, ‖w i k • a i‖) = ∑' i, ‖a i‖ := by
  have hsum := summable_partition a ha w hw hws hw1
  calc
    _ = ∑' i, ∑' k, ‖w i k • a i‖ := hsum.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro i
      have hn (k : κ) : ‖w i k • a i‖ = w i k * ‖a i‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i k)]
      simp_rw [hn]
      rw [tsum_mul_right, hw1 i, one_mul]

abbrev Scale := (ℕ × ℕ) × ℕ

/-- Three genuine spatial dyadic windows. -/
def weight (x : Fin 3 → ℝ) (n : Scale) : ℝ :=
  piece n.1.1 (x 0) * piece n.1.2 (x 1) * piece n.2 (x 2)

theorem weight_nonneg (x : Fin 3 → ℝ) (n : Scale) : 0 ≤ weight x n :=
  mul_nonneg (mul_nonneg (piece_nonneg _ _) (piece_nonneg _ _)) (piece_nonneg _ _)

theorem summable_norm_weight (x : Fin 3 → ℝ) : Summable (fun n => ‖weight x n‖) := by
  have h0 : Summable (fun n : ℕ => ‖piece n (x 0)‖) := (summable_piece (x 0)).norm
  have h1 : Summable (fun n : ℕ => ‖piece n (x 1)‖) := (summable_piece (x 1)).norm
  have h2 : Summable (fun n : ℕ => ‖piece n (x 2)‖) := (summable_piece (x 2)).norm
  have h01 : Summable (fun n : ℕ × ℕ => ‖piece n.1 (x 0) * piece n.2 (x 1)‖) :=
    Summable.mul_norm (f := fun n => piece n (x 0)) (g := fun n => piece n (x 1)) h0 h1
  exact Summable.mul_norm (f := fun n : ℕ × ℕ => piece n.1 (x 0) * piece n.2 (x 1))
    (g := fun n => piece n (x 2)) h01 h2

theorem summable_weight (x : Fin 3 → ℝ) : Summable (weight x) := (summable_norm_weight x).of_norm

theorem tsum_weight (x : Fin 3 → ℝ) (hx : ∀ i, 1 ≤ x i) : ∑' n, weight x n = 1 := by
  have h0 := (summable_piece (x 0)).norm
  have h1 := (summable_piece (x 1)).norm
  have h2 := (summable_piece (x 2)).norm
  have h01 := Summable.mul_norm (f := fun n => piece n (x 0)) (g := fun n => piece n (x 1)) h0 h1
  have he := tsum_mul_tsum_of_summable_norm
    (f := fun n : ℕ × ℕ => piece n.1 (x 0) * piece n.2 (x 1))
    (g := fun n => piece n (x 2)) h01 h2
  change (∑' n : Scale, piece n.1.1 (x 0) * piece n.1.2 (x 1) * piece n.2 (x 2)) = 1
  rw [← he, ← tsum_mul_tsum_of_summable_norm
    (f := fun n => piece n (x 0)) (g := fun n => piece n (x 1)) h0 h1]
  rw [tsum_piece (hx 0), tsum_piece (hx 1), tsum_piece (hx 2)]
  norm_num

/-- Exact three-dimensional dyadic refinement, including all norm summability obligations. -/
theorem dyadic_decomposition {ι : Type*} (a : ι → ℂ) (ha : Summable (fun i => ‖a i‖))
    (x : ι → Fin 3 → ℝ) (hx : ∀ i j, 1 ≤ x i j) :
    (∑' i, a i) = ∑' n : Scale, ∑' i, weight (x i) n • a i :=
  tsum_partition a ha (fun i => weight (x i)) (fun i => weight_nonneg (x i))
    (fun i => summable_weight (x i)) (fun i => tsum_weight (x i) (hx i))

theorem summable_dyadic {ι : Type*} (a : ι → ℂ) (ha : Summable (fun i => ‖a i‖))
    (x : ι → Fin 3 → ℝ) (hx : ∀ i j, 1 ≤ x i j) :
    Summable (fun v : ι × Scale => ‖weight (x v.1) v.2 • a v.1‖) :=
  summable_partition a ha (fun i => weight (x i)) (fun i => weight_nonneg (x i))
    (fun i => summable_weight (x i)) (fun i => tsum_weight (x i) (hx i))

end DirichletWeylBound.DyadicSeries
