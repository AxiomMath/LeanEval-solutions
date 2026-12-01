module

public import LeanEval.Ore.Lie.PSU.Small2.DataStubs
public import LeanEval.Ore.Lie.GLNielsen.FamGe4
public import LeanEval.Ore.Lie.GLNielsen.FamGe4b

/-!
# P3c: `exists_famPoly_ge4` (polynomial families for `m ≥ 4`, `q ≥ 4`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Polynomial CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.GLNielsen

variable {K : Type} [Field K] {σ : K →+* K}

section pairs

variable (hσσ : ∀ x, σ (σ x) = x)
include hσσ

theorem nf_mul_fixed {w v : K} (hw : σ w ≠ w) (hv : σ v = v) (hv0 : v ≠ 0) : w * v ≠ 1 := by
  intro h
  apply hw
  have : w = v⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [this, map_inv₀, hv]

theorem fixed_mul_nf {w v : K} (hw : σ w ≠ w) (hv : σ v = v) (hv0 : v ≠ 0) : v * w ≠ 1 := by
  rw [mul_comm]; exact nf_mul_fixed hσσ hw hv hv0

theorem sq_ne_one_of_nf {w : K} (hw : σ w ≠ w) : w * w ≠ 1 := by
  intro h
  have h2 : (w - 1) * (w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · apply hw; rw [sub_eq_zero.1 h3, map_one]
  · apply hw; rw [eq_neg_of_add_eq_zero_left h3, map_neg, map_one]

theorem nf_inv {w : K} (hw : σ w ≠ w) : σ w⁻¹ ≠ w⁻¹ := by
  rw [map_inv₀]; intro h; exact hw (inv_injective h)

theorem pairs_f {α β : K} (hnf : σ α ≠ α) (hβ : σ β = β) (hβ0 : β ≠ 0) (hβ2 : β * β ≠ 1)
    (hN : α * σ α ≠ 1) :
    ∀ s ∈ ({α, σ α, β} : Set K), ∀ t ∈ ({α, σ α, β} : Set K), s * σ t ≠ 1 := by
  have hnf' : σ (σ α) ≠ σ α := by rw [hσσ]; exact fun h => hnf h.symm
  rintro s hs t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;> rw [hs, ht]
  · exact hN
  · rw [hσσ]; exact sq_ne_one_of_nf hσσ hnf
  · rw [hβ]; exact nf_mul_fixed hσσ hnf hβ hβ0
  · exact sq_ne_one_of_nf hσσ hnf'
  · rw [hσσ, mul_comm]; exact hN
  · rw [hβ]; exact nf_mul_fixed hσσ hnf' hβ hβ0
  · exact fixed_mul_nf hσσ hnf' hβ hβ0
  · rw [hσσ]; exact fixed_mul_nf hσσ hnf hβ hβ0
  · rw [hβ]; exact hβ2

theorem pairs_g {α β : K} (hnf : σ α ≠ α) (hβ : σ β = β) (hβ0 : β ≠ 0) (hβ2 : β * β ≠ 1)
    (hN : α * σ α ≠ 1) :
    ∀ s ∈ ({σ α, (σ α)⁻¹, β⁻¹} : Set K), ∀ t ∈ ({σ α, (σ α)⁻¹, β⁻¹} : Set K), s * σ t ≠ 1 := by
  have hnf' : σ (σ α) ≠ σ α := by rw [hσσ]; exact fun h => hnf h.symm
  have hβi : σ β⁻¹ = β⁻¹ := by rw [map_inv₀, hβ]
  have hβi0 : β⁻¹ ≠ 0 := inv_ne_zero hβ0
  have hα0 : α ≠ 0 := fun h => hnf (by rw [h, map_zero])
  have hσα0 : σ α ≠ 0 := fun h => hα0 (by rw [← hσσ α, h, map_zero])
  rintro s hs t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
  rcases hs with hs | hs | hs <;> rcases ht with ht | ht | ht <;> rw [hs, ht]
  · rw [hσσ, mul_comm]; exact hN
  · rw [map_inv₀, hσσ]
    intro h
    exact hnf ((mul_inv_eq_one₀ hα0).1 h)
  · rw [hβi]; exact nf_mul_fixed hσσ hnf' hβi hβi0
  · rw [hσσ]
    intro h
    exact hnf ((inv_mul_eq_one₀ hσα0).1 h)
  · rw [map_inv₀, hσσ, ← mul_inv, mul_comm]
    intro h
    exact hN (inv_eq_one.1 h)
  · rw [hβi]; exact nf_mul_fixed hσσ (nf_inv hσσ hnf') hβi hβi0
  · rw [hσσ]; exact fixed_mul_nf hσσ hnf hβi hβi0
  · rw [map_inv₀, hσσ]; exact fixed_mul_nf hσσ (nf_inv hσσ hnf) hβi hβi0
  · rw [hβi]; intro h; apply hβ2
    have : (β * β)⁻¹ = 1 := by rw [mul_inv]; exact h
    exact inv_eq_one.1 this

end pairs

end CFSG.LeanEval.Ore.SUn.Cell
