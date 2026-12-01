module

public import LeanEval.Ore.Lie.GLNielsen.Lemma7A

/-!
# Lemma 7 assembly (part B): triangularity of the reindexed block diagonals
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix

variable {K : Type*} [Field K] {m k : ℕ}

theorem lt_cc (a b : Fin m) : (Fin.castAdd k a < Fin.castAdd k b) ↔ a < b := by
  simp only [Fin.lt_def, Fin.coe_castAdd]

theorem lt_nn (a b : Fin k) : (Fin.natAdd m a < Fin.natAdd m b) ↔ a < b := by
  simp only [Fin.lt_def, Fin.coe_natAdd]; omega

section Lam

variable (L₁ : Matrix (Fin m) (Fin m) K) (L₂ : Matrix (Fin k) (Fin k) K)

theorem lam_low (h1 : ∀ i j, i < j → L₁ i j = 0) (h2 : ∀ i j, i < j → L₂ i j = 0)
    (i j : Fin (m + k)) (hij : (i.val < m ↔ j.val < m)) (hlt : i < j) :
    reix (fromBlocks L₁ 0 0 L₂) i j = 0 := by
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b =>
      simp only [reix_cc, fromBlocks_apply₁₁]
      exact h1 a b ((lt_cc _ _).1 hlt)
    | right b =>
        simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hij; have := a.isLt; have := b.isLt; omega
  | right a =>
    induction j using Fin.addCases with
    | left b =>
        simp only [Fin.coe_castAdd, Fin.coe_natAdd] at hij; have := a.isLt; have := b.isLt; omega
    | right b =>
      simp only [reix_nn, fromBlocks_apply₂₂]
      exact h2 a b ((lt_nn _ _).1 hlt)

theorem lam_blk (i j : Fin (m + k)) (hi : m ≤ i.val) (hj : j.val < m) :
    reix (fromBlocks L₁ 0 0 L₂) i j = 0 := by
  induction i using Fin.addCases with
  | left a => simp only [Fin.coe_castAdd] at hi; have := a.isLt; omega
  | right a =>
    induction j using Fin.addCases with
    | left b => simp
    | right b => simp only [Fin.coe_natAdd] at hj; have := b.isLt; omega

theorem lam_diag (h1 : ∀ i, L₁ i i ≠ 0) (h2 : ∀ i, L₂ i i ≠ 0) (i : Fin (m + k)) :
    reix (fromBlocks L₁ 0 0 L₂) i i ≠ 0 := by
  induction i using Fin.addCases with
  | left a => simpa using h1 a
  | right a => simpa using h2 a

theorem upp_low (h1 : ∀ i j, j < i → L₁ i j = 0) (h2 : ∀ i j, j < i → L₂ i j = 0)
    (i j : Fin (m + k)) (hlt : j < i) :
    reix (fromBlocks L₁ 0 0 L₂) i j = 0 := by
  induction i using Fin.addCases with
  | left a =>
    induction j using Fin.addCases with
    | left b =>
      simp only [reix_cc, fromBlocks_apply₁₁]
      exact h1 a b ((lt_cc _ _).1 hlt)
    | right b =>
      simp only [Fin.lt_def, Fin.coe_castAdd, Fin.coe_natAdd] at hlt; have := a.isLt; omega
  | right a =>
    induction j using Fin.addCases with
    | left b => simp
    | right b =>
      simp only [reix_nn, fromBlocks_apply₂₂]
      exact h2 a b ((lt_nn _ _).1 hlt)

end Lam

end CFSG.LeanEval.Ore.GLNielsen
