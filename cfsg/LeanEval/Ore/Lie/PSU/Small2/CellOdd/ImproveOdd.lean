module

public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.ReduceOdd
public import LeanEval.Ore.Lie.PSU.Small2.CellOdd.ImproveOddTwo
public import LeanEval.Ore.Lie.PSU.Small2.Defs

/-!
# Leaf (II): the nonscalar move for odd `n`

Input: `g = x · lev(l, 1) · z` with `det l` σ-fixed and nonzero lower-left block.  Output: a conjugate
`x' · lev(l', 1) · z'` with `l'` NONSCALAR and `det l'` still σ-fixed.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

theorem odd_nonscalar_of_core (hσ : ∀ x, σ (σ x) = x) (hcore : OddUCore σ m)
    (g : GL (Fin (m + 1 + m)) K) (hg : g ∈ SUn σ (m + 1 + m))
    {x z : GL (Fin (m + 1 + m)) K} (hx : x ∈ radUO σ m) (hz : z ∈ radVO σ m)
    (l : GL (Fin m) K)
    (hlfix : (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det)
    (hgeq : g = x * levEltO σ m l 1 * z)
    (hC : toBlocks₂₁ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) ≠ 0) :
    ∃ c ∈ SUn σ (m + 1 + m), ∃ x' ∈ radUO σ m, ∃ z' ∈ radVO σ m, ∃ l' : GL (Fin m) K,
      (l' : Matrix (Fin m) (Fin m) K).det = σ (l' : Matrix (Fin m) (Fin m) K).det ∧
      (∀ a : K, (l' : Matrix (Fin m) (Fin m) K) ≠ a • 1) ∧
      c * g * c⁻¹ = x' * levEltO σ m l' 1 * z' := by
  by_cases hl : ∀ a : K, (l : Matrix (Fin m) (Fin m) K) ≠ a • 1
  · exact ⟨1, (SUn σ _).one_mem, x, hx, z, hz, l, hlfix, hl, by rw [hgeq]; simp⟩
  · push Not at hl
    obtain ⟨v, Y1, Y2, hzY, -⟩ := radVO_Y hσ hz
    have hY : Y1 ≠ 0 ∨ Y2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨A, B, Y1', Y2', hblk, v', hzY'⟩ := ldu_blocks hx hz l 1
      have hYY : fromCols Y1' Y2' = fromCols Y1 Y2 := lowB_fromCols (hzY'.symm.trans hzY)
      obtain ⟨rfl, rfl⟩ := fromCols_inj hYY
      apply hC
      rw [hgeq, hblk, toBlocks_fromBlocks₂₁, hcon.1, hcon.2]
      simp
    have hg' : x * levEltO σ m l 1 * z ∈ SUn σ (m + 1 + m) := by rw [← hgeq]; exact hg
    obtain ⟨c, hc, x', hx', z', hz', l', hf, hns, heq⟩ := hcore hx hz l hzY hY hg' hlfix hl
    exact ⟨c, hc, x', hx', z', hz', l', hf, hns, by rw [hgeq]; exact heq⟩

theorem odd_nonscalar {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (g : GL (Fin (m + 1 + m)) K)
    (hg : g ∈ SUn σ (m + 1 + m))
    (hnc : ∀ a : K, (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) ≠ a • 1)
    {x z : GL (Fin (m + 1 + m)) K} (hx : x ∈ radUO σ m) (hz : z ∈ radVO σ m)
    (l : GL (Fin m) K)
    (hlfix : (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det)
    (hgeq : g = x * levEltO σ m l 1 * z)
    (hC : toBlocks₂₁ (rrO K m (g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K)) ≠ 0) :
    (∃ c ∈ SUn σ (m + 1 + m), ∃ x' ∈ radUO σ m, ∃ z' ∈ radVO σ m, ∃ l' : GL (Fin m) K,
      (l' : Matrix (Fin m) (Fin m) K).det = σ (l' : Matrix (Fin m) (Fin m) K).det ∧
      (∀ a : K, (l' : Matrix (Fin m) (Fin m) K) ≠ a • 1) ∧
      c * g * c⁻¹ = x' * levEltO σ m l' 1 * z') ∨
    (q = 2 ∧ ((g : Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) K) - 1).rank = 1) := by
  refine Or.inl (odd_nonscalar_of_core hσ ?_ g hg hx hz l hlfix hgeq hC)
  by_cases h2 : q = 2
  · exact oddUCore_two hσq hσ hK h2 hm
  · exact oddUCore_ge3 hσq hσ hK (by omega) hm

end CFSG.LeanEval.Ore.SUn.Cell
