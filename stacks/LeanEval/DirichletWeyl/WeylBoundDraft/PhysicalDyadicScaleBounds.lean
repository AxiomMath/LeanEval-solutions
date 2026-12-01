module
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalDyadicIndices
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.PhysicalDyadicScaleBounds
open PhysicalDyadicIndices

lemma zero_scale {S : Finset Base} {Q L : ℝ} (hS : ∀p∈S,∀i,(2:ℝ)^(zeroEncode p i)≤Q^L)
    {v : Fin 4 → ℕ} (hv : v∈zeros S) (i : Fin 4) : (2:ℝ)^(v i)≤Q^L := by
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
  exact hS p hp i

lemma block_scale {S : Finset Base} {N : ℕ} {Q L : ℝ}
    (hS : ∀p∈S,∀i,(2:ℝ)^(zeroEncode p i)≤Q^L) (hN : (2:ℝ)^N≤Q^L)
    {v : Fin 7 → ℕ} (hv : v∈blocks N S) (i : Fin 7) : (2:ℝ)^(v i)≤Q^L := by
  obtain ⟨⟨p,k⟩,hp,rfl⟩ := Finset.mem_image.mp hv
  have hpS := (Finset.mem_product.mp hp).1
  have hk (j : Fin 3) : (2:ℝ)^((k j).val)≤Q^L :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (k j).isLt.le).trans hN
  fin_cases i
  · exact hS p hpS 0
  · exact hS p hpS 1
  · exact hS p hpS 2
  · exact hk 0
  · exact hk 1
  · exact hk 2
  · exact hS p hpS 3

end DirichletWeylBound.PhysicalDyadicScaleBounds
