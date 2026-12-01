module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.Ldu
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.MakeCWeyl2
public import LeanEval.Ore.Lie.PSU.Small.Cell13

/-!
# Leaf (a): make the lower-left block nonzero (statement; owner: 545075cb)

If `g ∈ SUn` is nonscalar and its `W'`-corner is invertible but its lower-left block `rrO g ₂₁` vanishes
(i.e. `g` stabilises `W ⊕ e`, `z = 1` in the LDU form), find a conjugate with invertible corner and nonzero
lower-left block.  Then `det_step` applies (`Y ≠ 0`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

theorem exists_conj_C_ne (hσ : ∀ x, σ (σ x) = x) (hne : ∃ x, σ x ≠ x) (hm : 2 ≤ m)
    (g : GL (Fin (m + 1 + m)) K) (hg : g ∈ SUn σ (m + 1 + m))
    (hnc : ∀ a : K, (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) ≠ a • 1)
    (hD : IsUnit (toBlocks₂₂ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))))
    (hC0 : toBlocks₂₁ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) = 0) :
    ∃ c ∈ SUn σ (m + 1 + m),
      IsUnit (toBlocks₂₂ (rrO K m ((c * g * c⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K))) ∧
      toBlocks₂₁ (rrO K m ((c * g * c⁻¹ : GL (Fin (m + 1 + m)) K) :
        Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) ≠ 0 :=
  exists_conj_C_ne_weyl hσ hne hm g hg hnc hD hC0

end CFSG.LeanEval.Ore.SUn.Cell
