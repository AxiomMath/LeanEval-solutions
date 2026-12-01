module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.AltZeta.Young
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Boundedness of `Σ_{λ ⊢ n} (f^λ)^(-4)`

Combining `two_pow_le_standardCount` and `card_filter_rowLen_zero_le`: the diagrams with
`λ₁ ≥ λ'₁` and `λ₁ = n - k` contribute at most `2^k · 2^(-4⌊k/2⌋) ≤ 4 · 2^(-k)`, summing to `≤ 8`;
transposition handles `λ'₁ ≥ λ₁`.

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), leaf `AltZeta`.

Reference: Liebeck–Shalev, J. Algebra 276 (2004) §2 (`ζ_{S_n}(s)` bounded for `s ≥ 4`; cf. Lulov's thesis).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

open TauCeti

/-- Transposition of partitions of `n`. -/
noncomputable def transposePartition {n : ℕ} (μ : n.Partition) : n.Partition :=
  YoungDiagram.toPartition (YoungDiagram.ofPartition μ).transpose (by simp)

/-- The diagram of the transposed partition is the transposed diagram. -/
theorem ofPartition_transposePartition {n : ℕ} (μ : n.Partition) :
    YoungDiagram.ofPartition (transposePartition μ) = (YoungDiagram.ofPartition μ).transpose :=
  YoungDiagram.ofPartition_toPartition _

/-- Transposing a partition twice returns the partition. -/
theorem transposePartition_transposePartition {n : ℕ} (μ : n.Partition) :
    transposePartition (transposePartition μ) = μ := by
  apply YoungDiagram.ofPartition_injective
  rw [ofPartition_transposePartition, ofPartition_transposePartition, YoungDiagram.transpose_transpose]

/-- The first row of a Young diagram has at most `card μ` cells. -/
theorem rowLen_zero_le_card (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  rw [YoungDiagram.rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The numerical estimate `2^k / 2^(4⌊k/2⌋) ≤ 4 / 2^k`. -/
theorem two_pow_mul_inv_le (k : ℕ) :
    (2 : ℝ) ^ k * ((2 : ℝ) ^ (4 * (k / 2)))⁻¹ ≤ 4 * (1 / 2) ^ k := by
  rw [one_div, inv_pow, ← div_eq_mul_inv, mul_comm, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The fibre of `λ₁ = n - k` contributes at most `4 / 2^k`. -/
theorem sum_fibre_le (n k : ℕ) :
    ∑ μ ∈ ((Finset.univ : Finset n.Partition).filter
      (fun μ => (YoungDiagram.ofPartition μ).colLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0)).filter
      (fun μ => n - (YoungDiagram.ofPartition μ).rowLen 0 = k), ((standardCount (YoungDiagram.ofPartition μ) : ℝ) ^ 4)⁻¹ ≤
      4 * (1 / 2) ^ k := by
  set S := ((Finset.univ : Finset n.Partition).filter
      (fun μ => (YoungDiagram.ofPartition μ).colLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0)).filter
      (fun μ => n - (YoungDiagram.ofPartition μ).rowLen 0 = k) with hS
  have hterm : ∀ μ ∈ S, ((standardCount (YoungDiagram.ofPartition μ) : ℝ) ^ 4)⁻¹ ≤
      ((2 : ℝ) ^ (4 * (k / 2)))⁻¹ := by
    intro μ hμ
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    have h := two_pow_le_standardCount (YoungDiagram.ofPartition μ)
    rw [YoungDiagram.card_ofPartition, max_eq_left hμ.1, hμ.2] at h
    have h' : ((2 : ℝ) ^ (k / 2)) ≤ standardCount (YoungDiagram.ofPartition μ) := by exact_mod_cast h
    refine inv_anti₀ (by positivity) ?_
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h' 4
  have hcard : S.card ≤ 2 ^ k := by
    refine le_trans (Finset.card_le_card ?_) (card_filter_rowLen_zero_le n k)
    intro μ hμ
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hμ ⊢
    have := rowLen_zero_le_card (YoungDiagram.ofPartition μ)
    rw [YoungDiagram.card_ofPartition] at this
    omega
  calc _ ≤ ∑ _μ ∈ S, ((2 : ℝ) ^ (4 * (k / 2)))⁻¹ := Finset.sum_le_sum hterm
    _ = S.card * ((2 : ℝ) ^ (4 * (k / 2)))⁻¹ := by simp
    _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (4 * (k / 2)))⁻¹ := by
        gcongr
        exact_mod_cast hcard
    _ ≤ _ := two_pow_mul_inv_le k

/-- The part of the sum with `λ₁ ≥ λ'₁` is at most `8`. -/
theorem sum_filter_inv_pow_standardCount_le (n : ℕ) :
    ∑ μ ∈ (Finset.univ : Finset n.Partition).filter
      (fun μ => (YoungDiagram.ofPartition μ).colLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0),
      ((standardCount (YoungDiagram.ofPartition μ) : ℝ) ^ 4)⁻¹ ≤ 8 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun μ => n - (YoungDiagram.ofPartition μ).rowLen 0)
    (t := Finset.range (n + 1)) (fun μ _ => Finset.mem_range.2 (by omega))]
  calc _ ≤ ∑ k ∈ Finset.range (n + 1), 4 * (1 / 2 : ℝ) ^ k :=
        Finset.sum_le_sum fun k _ => sum_fibre_le n k
    _ = 4 * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ 4 * 2 := by gcongr; exact sum_geometric_two_le _
    _ = 8 := by norm_num

/-- The summand `1 / (f^λ)^4` is nonnegative. -/
theorem inv_pow_standardCount_nonneg {n : ℕ} (μ : n.Partition) :
    0 ≤ ((standardCount (YoungDiagram.ofPartition μ) : ℝ) ^ 4)⁻¹ :=
  inv_nonneg.2 (by positivity)

/-- The partition sum `Σ_{λ ⊢ n} (f^λ)^(-4)` is bounded by `16`. -/
theorem sum_inv_pow_standardCount_le (n : ℕ) :
    ∑ μ : n.Partition, ((standardCount (YoungDiagram.ofPartition μ) : ℝ) ^ 4)⁻¹ ≤ 16 := by
  set g : n.Partition → ℝ := fun μ => ((standardCount (YoungDiagram.ofPartition μ) : ℝ) ^ 4)⁻¹ with hg
  have hg0 : ∀ μ, 0 ≤ g μ := inv_pow_standardCount_nonneg
  set A := (Finset.univ : Finset n.Partition).filter
    (fun μ => (YoungDiagram.ofPartition μ).colLen 0 ≤ (YoungDiagram.ofPartition μ).rowLen 0) with hAdef
  set B := (Finset.univ : Finset n.Partition).filter
    (fun μ => (YoungDiagram.ofPartition μ).rowLen 0 ≤ (YoungDiagram.ofPartition μ).colLen 0) with hBdef
  have hA : ∑ μ ∈ A, g μ ≤ 8 := sum_filter_inv_pow_standardCount_le n
  have hB : ∑ μ ∈ B, g μ ≤ 8 := by
    refine le_trans (le_of_eq ?_) hA
    refine Finset.sum_nbij' transposePartition transposePartition ?_ ?_ ?_ ?_ ?_
    · intro μ hμ
      simp only [hAdef, hBdef, Finset.mem_filter, Finset.mem_univ, true_and,
        ofPartition_transposePartition, YoungDiagram.rowLen_transpose,
        YoungDiagram.colLen_transpose] at hμ ⊢
      exact hμ
    · intro μ hμ
      simp only [hAdef, hBdef, Finset.mem_filter, Finset.mem_univ, true_and,
        ofPartition_transposePartition, YoungDiagram.rowLen_transpose,
        YoungDiagram.colLen_transpose] at hμ ⊢
      exact hμ
    · intro μ _; exact transposePartition_transposePartition μ
    · intro μ _; exact transposePartition_transposePartition μ
    · intro μ _
      simp only [hg, ofPartition_transposePartition, standardCount_transpose]
  have hsub : (Finset.univ : Finset n.Partition) ⊆ A ∪ B := by
    intro μ _
    simp only [hAdef, hBdef, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_total _ _
  calc ∑ μ, g μ ≤ ∑ μ ∈ A ∪ B, g μ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun μ _ _ => hg0 μ
    _ ≤ ∑ μ ∈ A, g μ + ∑ μ ∈ B, g μ := by
        rw [← Finset.sum_union_inter (s₁ := A) (s₂ := B)]
        have := Finset.sum_nonneg (s := A ∩ B) fun μ _ => hg0 μ
        linarith
    _ ≤ 16 := by linarith

end NikolovSegal.KeyThm.T1
