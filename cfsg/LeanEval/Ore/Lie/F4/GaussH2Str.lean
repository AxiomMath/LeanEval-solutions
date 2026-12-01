module

public import LeanEval.Ore.Lie.F4.GaussH2Defs
public import LeanEval.Ore.Lie.F4.GaussH2StrAux

/-!
# H2′ W1: `UnitStr` (unit structure constants) per type and characteristic.

Worker task: prove the three instance lemmas by case analysis on the (finite, explicit) root data:
the strings `stringUp/stringDown` have `stringUp+1`, `stringDown+1 ≤ 1` for simply-laced types,
`≤ 2` for F4, `≤ 3` for G2 whenever the relevant neighbour is a root; Cartan entries have
absolute value `≤ 1, 2, 3` respectively.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley

theorem unitStr_of_bounds {τ : Tag} {K : Type} [Field K] (M : ℕ)
    (hK : ∀ n : ℕ, 0 < n → n ≤ M → (n : K) ≠ 0)
    (hsum : ∀ {α : Fin τ.rank → ℤ}, IsRoot τ α → ∀ i : Fin τ.rank,
      α ≠ Pi.single i 1 → α ≠ -Pi.single i 1 → stringUp τ i α + stringDown τ i α ≤ M)
    (hcart : ∀ i j : Fin τ.rank, i ≠ j → (τ.cartan i j).natAbs ≤ M) : UnitStr τ K := by
  refine ⟨fun j γ hγ h1 h2 hr => ?_, fun j γ hγ h1 h2 hr => ?_, fun i j hne hij => ?_⟩
  · have hs := hsum hγ j h1 h2
    have := ((isRoot_add_smul_single_iff hγ j h1 h2).2 (-1)).1
      (by simpa [sub_eq_add_neg] using hr)
    exact hK _ (by omega) (by omega)
  · have hs := hsum hγ j h1 h2
    have := ((isRoot_add_smul_single_iff hγ j h1 h2).2 1).1 (by simpa using hr)
    exact hK _ (by omega) (by omega)
  · exact hK _ (Int.natAbs_pos.2 hij) (hcart i j hne)

theorem unitStr_simplyLaced {τ : Tag} (hτ : τ = Tag.D4 ∨ τ = Tag.E6 ∨ τ = Tag.E7 ∨ τ = Tag.E8)
    (K : Type) [Field K] : UnitStr τ K := by
  refine unitStr_of_bounds 1 ?_ ?_ (fun i j h => cartan_natAbs_le_simplyLaced hτ i j h)
  · intro n h0 h1
    obtain rfl : n = 1 := by omega
    simp
  · intro α hα i h1 h2
    rcases hτ with rfl | rfl | rfl | rfl
    exacts [sum_le_D4 hα i h1 h2, sum_le_E6 hα i h1 h2, sum_le_E7 hα i h1 h2, sum_le_E8 hα i h1 h2]

theorem unitStr_F4 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) : UnitStr Tag.F4 K := by
  refine unitStr_of_bounds 2 ?_ (fun hα i h1 h2 => sum_le_F4 hα i h1 h2) cartan_natAbs_le_F4
  intro n h0 h1
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · simp
  · exact_mod_cast h2

theorem unitStr_G2 {K : Type} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    UnitStr Tag.G2 K := by
  refine unitStr_of_bounds 3 ?_ (fun hα i h1 h2 => sum_le_G2 hα i h1 h2) cartan_natAbs_le_G2
  intro n h0 h1
  obtain rfl | rfl | rfl : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  · simp
  · exact_mod_cast h2
  · exact_mod_cast h3

/-- Every `(τ, K)` is covered by `UnitStr` or by the exceptional characteristics. -/
theorem unitStr_or_exceptional (τ : Tag) (K : Type) [Field K] :
    UnitStr τ K ∨ (τ = Tag.F4 ∧ (2 : K) = 0) ∨ (τ = Tag.G2 ∧ ((2 : K) = 0 ∨ (3 : K) = 0)) := by
  by_cases h : UnitStr τ K
  · exact Or.inl h
  · right
    cases τ
    · -- G2
      right; refine ⟨rfl, ?_⟩
      by_contra hc
      push Not at hc
      exact h (unitStr_G2 hc.1 hc.2)
    · left; refine ⟨rfl, ?_⟩
      by_contra hc
      exact h (unitStr_F4 hc)
    all_goals exact absurd (unitStr_simplyLaced (by simp) K) h

end CFSG.LeanEval.Ore.Chev
