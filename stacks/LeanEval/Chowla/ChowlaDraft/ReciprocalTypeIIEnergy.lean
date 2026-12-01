import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalEnergyMonic
import LeanEval.Chowla.ChowlaDraft.ReciprocalExtendedExponents

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Energy exponent bound for Type II reciprocal sums

Turns the monic-energy bound into an explicit exponent bound (`exists_reciprocalMonicEnergy_exponent_bound`) with a fourth-root real-analysis lemma.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped Polynomial BigOperators Classical
noncomputable section

/-- Compress the exact short-energy sum into its larger power, retaining the long branch. -/
theorem reciprocalEnergyFactor_le (q : ℝ) (hq : 1≤ q) (c t : ℕ) :
    (if t≤ c then q^(2*t)+q^((7*(t : ℝ)-c)/2) else q^(4*(t : ℝ)-c))≤
      2*q^(reciprocalEnergyExponent c t) := by
  by_cases ht : t≤ c
  · have ht' : (t : ℝ)≤ c := by exact_mod_cast ht
    rw [ite_eq_left ht,reciprocalEnergyExponent,ite_eq_left ht']
    have h₁ : q^(2*t)≤ q^(max (2*(t : ℝ)) (7*(t : ℝ)/2-c/2)) := by
      rw [←Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hq
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using le_max_left (2*(t : ℝ)) (7*(t : ℝ)/2-c/2)
    have h₂ : q^((7*(t : ℝ)-c)/2)≤ q^(max (2*(t : ℝ)) (7*(t : ℝ)/2-c/2)) := by
      apply Real.rpow_le_rpow_of_exponent_le hq
      have hh := le_max_right (2*(t : ℝ)) (7*(t : ℝ)/2-c/2)
      linarith only [hh]
    linarith only [h₁,h₂]
  · have ht' : ¬(t : ℝ)≤ c := by exact_mod_cast ht
    rw [ite_eq_right ht,reciprocalEnergyExponent,ite_eq_right ht']
    have hh : 0≤ q^(4*(t : ℝ)-c) := Real.rpow_nonneg (le_trans zero_le_one hq) _
    linarith only [hh]

/-- The exact energy exponent is available uniformly before all conductor moduli and shell degrees. -/
theorem exists_reciprocalMonicEnergy_exponent_bound {F : Type*} [Field F] [Finite F]
    (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0< K ∧ ∀ C : F[X], C.Monic → Squarefree C → ∀ t : ℕ,
      (reciprocalMonicEnergy C t : ℝ)≤ K*(Nat.card F : ℝ)^(η*((C.natDegree : ℝ)+t))*
        (Nat.card F : ℝ)^(reciprocalEnergyExponent C.natDegree t) := by
  obtain ⟨K,hK,henergy⟩ := exists_reciprocalMonicEnergy_bound (F := F) η hη
  refine ⟨2*K,by positivity,fun C hC hsC t => ?_⟩
  have hq : (1 : ℝ)≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  calc
    _ ≤ K*(Nat.card F : ℝ)^(η*((C.natDegree : ℝ)+t))*
        (if t≤ C.natDegree then (Nat.card F : ℝ)^(2*t)+(Nat.card F : ℝ)^((7*(t : ℝ)-C.natDegree)/2)
        else (Nat.card F : ℝ)^(4*(t : ℝ)-C.natDegree)) := henergy C hC hsC t
    _ ≤ K*(Nat.card F : ℝ)^(η*((C.natDegree : ℝ)+t))*
        (2*(Nat.card F : ℝ)^(reciprocalEnergyExponent C.natDegree t)) :=
      mul_le_mul_of_nonneg_left (reciprocalEnergyFactor_le _ hq _ _) (by positivity)
    _ = _ := by ring

/-- Take a fourth root without placing a degree-dependent quantity in the implicit constant. -/
theorem fourth_root_rpow_bound {A C q L P E : ℝ} (hq : 0< q)
    (h : A^4≤ C*q^L*q^P*q^E) :
    A≤ max 1 C*q^(L/4)*q^(P/4+E/4) := by
  let K := max 1 C
  have hK : 1≤ K := le_max_left _ _
  have hCK : C≤ K^4 := (le_max_right 1 C).trans (by
    calc
      K = K^1 := by simp
      _ ≤ K^4 := pow_le_pow_right₀ hK (by norm_num))
  have hL : (q^(L/4))^4=q^L := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hq.le]
    congr 1
    norm_num
  have hPE : (q^(P/4+E/4))^4=q^(P+E) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hq.le]
    congr 1
    norm_num
    ring
  apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ)≠0) (by positivity)
  calc
    _ ≤ C*q^L*q^P*q^E := h
    _ ≤ K^4*q^L*q^P*q^E := by
      gcongr
    _ = (K*q^(L/4)*q^(P/4+E/4))^4 := by
      rw [mul_pow,mul_pow,hL,hPE,Real.rpow_add hq]
      ring

end
end ChowlaAndTwinPrimeOverFqT
