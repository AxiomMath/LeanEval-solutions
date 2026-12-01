import Mathlib
import LeanEval.Chowla.ChowlaDraft.ReciprocalTypeIIEnergy
import LeanEval.Chowla.ChowlaDraft.ReciprocalTypeIISupport

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Type II reciprocal sums

Existence of power-saving bounds for the Type II bilinear reciprocal sums, in energy, direct and symmetric forms.
-/

section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped Polynomial BigOperators Classical
noncomputable section
variable {F : Type*} [Field F] [Finite F]

/-- The general all-range Type II bound retains the maximum prefactor and exact energy exponent. -/
theorem exists_reciprocalTypeII_energy_bound (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0< K ∧ ∀ (C N : F[X]), C.Monic → Squarefree C →
      ∀ (ψ : AddChar (AdjoinRoot C) ℂ), ψ.IsPrimitive →
      ∀ (b : AdjoinRoot C), IsUnit b → ∀ (α β : F[X] → ℂ),
      (∀ f, ‖α f‖≤1) → (∀ g, ‖β g‖≤1) → ∀ s t : ℕ,
      ‖reciprocalTypeII C N ψ b α β s t‖≤ K*(Nat.card F : ℝ)^(η*((C.natDegree : ℝ)+t))*
        (Nat.card F : ℝ)^((3*(s : ℝ)+max (C.natDegree : ℝ) s)/4+
          reciprocalEnergyExponent C.natDegree t/4) := by
  obtain ⟨D,_hD,henergy⟩ := exists_reciprocalMonicEnergy_exponent_bound (F := F) (4*η) (by positivity)
  refine ⟨max 1 D,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun C N hC hsC ψ hψ b hb α β hα hβ s t => ?_⟩
  let := Fintype.ofFinite (UnitMonicDegree C t)
  have hm := monic_reciprocal_bilinear_fourth_moment_le hC.ne_zero ψ hψ b hb s
    (unitMonicReciprocalPhase (M := C) (s := t) 1)
    (reciprocalTypeIIWeight C N α s) (reciprocalTypeIIWeight C N β t)
    (reciprocalTypeIIWeight_norm_le C N α hα s) (reciprocalTypeIIWeight_norm_le C N β hβ t)
  have he := henergy C hC hsC t
  have hpre : (Nat.card F : ℝ)^(3*s+max C.natDegree s)=
      (Nat.card F : ℝ)^(3*(s : ℝ)+max (C.natDegree : ℝ) s) := by
    rw [←Real.rpow_natCast]
    congr 1
    push_cast
    rfl
  have hpow : ‖reciprocalTypeII C N ψ b α β s t‖^4≤
      D*(Nat.card F : ℝ)^((4*η)*((C.natDegree : ℝ)+t))*
        (Nat.card F : ℝ)^(3*(s : ℝ)+max (C.natDegree : ℝ) s)*
          (Nat.card F : ℝ)^(reciprocalEnergyExponent C.natDegree t) := by
    rw [reciprocalTypeII_eq_unit_sum]
    calc
      _ ≤ (Nat.card F : ℝ)^(3*s+max C.natDegree s)*(reciprocalMonicEnergy C t : ℝ) := by
        simpa only [tsum_fintype,reciprocalMonicEnergy,finiteAdditiveEnergy_eq_card_pairs] using hm
      _ ≤ (Nat.card F : ℝ)^(3*s+max C.natDegree s)*
          (D*(Nat.card F : ℝ)^((4*η)*((C.natDegree : ℝ)+t))*
            (Nat.card F : ℝ)^(reciprocalEnergyExponent C.natDegree t)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by rw [hpre]; ring
  have hq : (0 : ℝ)< Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have hh := fourth_root_rpow_bound hq hpow
  have hηe : (4*η)*((C.natDegree : ℝ)+t)/4=η*((C.natDegree : ℝ)+t) := by ring
  simpa only [hηe] using hh

/-- The extended Type II exponent bound for the literal original-modulus supported sum. -/
theorem exists_reciprocalTypeII_bound (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0< K ∧ ∀ (C N : F[X]), C.Monic → Squarefree C →
      ∀ (ψ : AddChar (AdjoinRoot C) ℂ), ψ.IsPrimitive →
      ∀ (b : AdjoinRoot C), IsUnit b → ∀ (α β : F[X] → ℂ),
      (∀ f, ‖α f‖≤1) → (∀ g, ‖β g‖≤1) → ∀ s t d m : ℕ,
      C.natDegree≤ m → (d : ℝ)/4< C.natDegree → 13*(d : ℝ)≤14*m →
      s+t=d → t≤ s → (m : ℝ)/4-(d : ℝ)/8< t →
      ‖reciprocalTypeII C N ψ b α β s t‖≤ K*(Nat.card F : ℝ)^(η*((m : ℝ)+d))*
        (Nat.card F : ℝ)^(3*(m : ℝ)/16+25*(d : ℝ)/32) := by
  obtain ⟨K,hK,hbound⟩ := exists_reciprocalTypeII_energy_bound (F := F) η hη
  refine ⟨K,hK,fun C N hC hsC ψ hψ b hb α β hα hβ s t d m hcm hdc hhi hst hts htu => ?_⟩
  have hq : (1 : ℝ)≤ Nat.card F := by exact_mod_cast Nat.card_pos (α := F)
  have he := reciprocal_extended_typeII (s := (s : ℝ)) (t := (t : ℝ)) (Nat.cast_nonneg m) hhi
    (by exact_mod_cast hcm) hdc (by exact_mod_cast hst) (by exact_mod_cast hts) htu
  have hdeg : (C.natDegree : ℝ)+t≤(m : ℝ)+d := by
    have hcm' : (C.natDegree : ℝ)≤ m := by exact_mod_cast hcm
    have htd : (t : ℝ)≤ d := by exact_mod_cast (show t≤ d by omega)
    linarith only [hcm',htd]
  have hηdeg := mul_le_mul_of_nonneg_left hdeg hη.le
  apply (hbound C N hC hsC ψ hψ b hb α β hα hβ s t).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hq hηdeg) hK.le)
    (Real.rpow_le_rpow_of_exponent_le hq he) (by positivity) (by positivity)

/-- Both factors above the Vaughan cutoff suffice; their relative order is immaterial. -/
theorem exists_reciprocalTypeII_symmetric_bound (η : ℝ) (hη : 0<η) :
    ∃ K : ℝ, 0< K ∧ ∀ (C N : F[X]), C.Monic → Squarefree C →
      ∀ (ψ : AddChar (AdjoinRoot C) ℂ), ψ.IsPrimitive →
      ∀ (b : AdjoinRoot C), IsUnit b → ∀ (α β : F[X] → ℂ),
      (∀ f, ‖α f‖≤1) → (∀ g, ‖β g‖≤1) → ∀ s t d m : ℕ,
      C.natDegree≤ m → (d : ℝ)/4< C.natDegree → 13*(d : ℝ)≤14*m →
      s+t=d → (m : ℝ)/4-(d : ℝ)/8< s → (m : ℝ)/4-(d : ℝ)/8< t →
      ‖reciprocalTypeII C N ψ b α β s t‖≤ K*(Nat.card F : ℝ)^(η*((m : ℝ)+d))*
        (Nat.card F : ℝ)^(3*(m : ℝ)/16+25*(d : ℝ)/32) := by
  obtain ⟨K,hK,hbound⟩ := exists_reciprocalTypeII_bound (F := F) η hη
  refine ⟨K,hK,fun C N hC hsC ψ hψ b hb α β hα hβ s t d m hcm hdc hhi hst hsu htu => ?_⟩
  rcases le_total t s with hts | hst'
  · exact hbound C N hC hsC ψ hψ b hb α β hα hβ s t d m hcm hdc hhi hst hts htu
  · rw [reciprocalTypeII_swap C N ψ b α β s t]
    exact hbound C N hC hsC ψ hψ b hb β α hβ hα t s d m hcm hdc hhi
      (by omega) hst' hsu

end
end ChowlaAndTwinPrimeOverFqT
