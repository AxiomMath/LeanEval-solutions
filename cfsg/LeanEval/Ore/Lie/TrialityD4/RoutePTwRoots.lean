module

public import LeanEval.Ore.Lie.TrialityD4.RoutePTwDefs
public import CFSG.ClassicalInvolution.Balance.BootstrapExoticG2Sl3

/-!
# ³D₄(q): twisted route P, numerical facts about the roots of `G₂` (levels and heights)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.ClassicalInvolution.Balance

theorem root_facts (j : Fin (Tag.rank .G2)) {β : Fin (Tag.rank .G2) → ℤ} (hβ : IsRoot .G2 β) :
    (0 < ht β → 0 ≤ lvl j β ∧ lvl j β ≤ 3) ∧ (ht β < 0 → -3 ≤ lvl j β ∧ lvl j β ≤ 0) ∧
      (0 < lvl j β → 0 < ht β) ∧ (lvl j β < 0 → ht β < 0) ∧
      (0 < ht β → lvl j β = 0 → β = Pi.single j 1) ∧
      (ht β < 0 → lvl j β = 0 → β = -Pi.single j 1) := by
  rw [isRoot_G2_iff_lt] at hβ
  obtain ⟨k, hk, rfl⟩ := hβ
  fin_cases j <;> interval_cases k <;> decide +kernel

theorem no_two_smul {β γ : Fin (Tag.rank .G2) → ℤ} (hβ : IsRoot .G2 β) (hγ : IsRoot .G2 γ) :
    β ≠ 2 • γ ∧ β ≠ -(2 • γ) := by
  rw [isRoot_G2_iff_lt] at hβ hγ
  obtain ⟨k, hk, rfl⟩ := hβ
  obtain ⟨l, hl, rfl⟩ := hγ
  revert k l
  decide +kernel

theorem lvl_single (j : Fin (Tag.rank .G2)) : lvl j (Pi.single j 1) = 0 := by
  fin_cases j <;> simp [lvl, Pi.single_apply, Fin.ext_iff]

theorem lvl_nsmul_add_nsmul (j : Fin (Tag.rank .G2)) (a b : ℕ) (δ γ : Fin (Tag.rank .G2) → ℤ) :
    lvl j (a • δ + b • γ) = a * lvl j δ + b * lvl j γ := by
  simp [lvl]

theorem ht_single (j : Fin (Tag.rank .G2)) : ht (Pi.single j 1 : Fin (Tag.rank .G2) → ℤ) = 1 := by
  simp [ht, Finset.sum_pi_single']

/-- Signed facts: `s = 1` positive roots, `s = -1` negative roots. -/
theorem root_facts_s (j : Fin (Tag.rank .G2)) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {β : Fin (Tag.rank .G2) → ℤ} (hβ : IsRoot .G2 β) :
    (0 < s * ht β → 0 ≤ s * lvl j β ∧ s * lvl j β ≤ 3) ∧
      (0 < s * lvl j β → 0 < s * ht β) ∧
      (0 < s * ht β → s * lvl j β = 0 → β = s • Pi.single j 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := root_facts j hβ
  rcases hs with rfl | rfl
  · simp only [one_mul, one_smul]
    exact ⟨h1, h3, h5⟩
  · refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
    · have := h2 (by linarith)
      constructor <;> linarith [this.1, this.2]
    · linarith [h4 (by linarith)]
    · have := h6 (by linarith) (by linarith)
      simpa using this

end CFSG.LeanEval.Ore.TrialityD4Core
