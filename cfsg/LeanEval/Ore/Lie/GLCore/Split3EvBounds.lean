module

public import LeanEval.Ore.Lie.GLCore.Split3Events

/-!
# Numerical bounds for the bad events (paper proof §2)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The rows of `mkL f` restricted to `U` are linearly dependent. -/
@[expose] def evDep (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V) (U : Submodule K V) :
    Set (Y.dualAnnihilator × Y.dualAnnihilator) :=
  {f | ∀ v1 ∈ U, ∀ v2 ∈ U, mkL Y ℓ0 f 0 v1 * mkL Y ℓ0 f 1 v2 = mkL Y ℓ0 f 1 v1 * mkL Y ℓ0 f 0 v2}

theorem evDep_subset (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V) (U : Submodule K V) :
    evDep Y ℓ0 U ⊆ evZero0 Y ℓ0 U ∪ ⋃ c : K, evCoef Y ℓ0 U c := by
  intro f hf
  by_cases h0 : ∀ u ∈ U, mkL Y ℓ0 f 0 u = 0
  · exact Or.inl h0
  · right
    push Not at h0
    obtain ⟨v1, hv1, hne⟩ := h0
    refine Set.mem_iUnion.mpr ⟨mkL Y ℓ0 f 1 v1 / mkL Y ℓ0 f 0 v1, fun u hu => ?_⟩
    have := hf v1 hv1 u hu
    field_simp
    linear_combination this

variable [Finite K] [FiniteDimensional K V]

theorem bound_zero (hq : Nat.card K = 3) (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V)
    (U : Submodule K V) (hD : 1 ≤ finrank K ↥(Y ⊔ U) - finrank K ↥Y) :
    9 * Nat.card (evZero Y ℓ0 U) ≤ Nat.card Y.dualAnnihilator ^ 2 := by
  have h1 := card_ann_mul hq Y U
  have h2 : 3 ≤ 3 ^ (finrank K ↥(Y ⊔ U) - finrank K ↥Y) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hD
  set a := Nat.card (Y ⊔ U).dualAnnihilator
  set M := Nat.card Y.dualAnnihilator
  have h3 : 3 * a ≤ M := by
    rw [← h1]; exact Nat.mul_le_mul_right _ h2
  have h4 := card_evZero_le Y ℓ0 U
  calc 9 * Nat.card (evZero Y ℓ0 U) ≤ 9 * a ^ 2 := Nat.mul_le_mul_left _ h4
    _ = (3 * a) ^ 2 := by ring
    _ ≤ M ^ 2 := Nat.pow_le_pow_left h3 2

theorem bound_dep (hq : Nat.card K = 3) (Y : Submodule K V) (ℓ0 : Fin 2 → Module.Dual K V)
    (U : Submodule K V) (hD : 2 ≤ finrank K ↥(Y ⊔ U) - finrank K ↥Y) :
    9 * Nat.card (evDep Y ℓ0 U) ≤ 4 * Nat.card Y.dualAnnihilator ^ 2 := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  have h1 := card_ann_mul hq Y U
  have h2 : 9 ≤ 3 ^ (finrank K ↥(Y ⊔ U) - finrank K ↥Y) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hD
  set a := Nat.card (Y ⊔ U).dualAnnihilator
  set M := Nat.card Y.dualAnnihilator
  have h3 : 9 * a ≤ M := by
    rw [← h1]; exact Nat.mul_le_mul_right _ h2
  have hsub := card_mono (evDep_subset Y ℓ0 U)
  have hu := card_union_le' (evZero0 Y ℓ0 U) (⋃ c : K, evCoef Y ℓ0 U c)
  have hi := card_iUnion_le_sum (fun c : K => evCoef Y ℓ0 U c)
  have hc : ∑ c : K, Nat.card (evCoef Y ℓ0 U c) ≤ ∑ _c : K, M * a :=
    Finset.sum_le_sum fun c _ => card_evCoef_le Y ℓ0 U c
  have hKc : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card]; exact hq
  rw [Finset.sum_const, Finset.card_univ, hKc, smul_eq_mul] at hc
  have h0 := card_evZero0_le Y ℓ0 U
  have hT : Nat.card (evDep Y ℓ0 U) ≤ 4 * (M * a) := by
    calc Nat.card (evDep Y ℓ0 U) ≤ Nat.card ↥(evZero0 Y ℓ0 U ∪ ⋃ c : K, evCoef Y ℓ0 U c) := hsub
      _ ≤ Nat.card (evZero0 Y ℓ0 U) + Nat.card ↥(⋃ c : K, evCoef Y ℓ0 U c) := hu
      _ ≤ a * M + 3 * (M * a) := Nat.add_le_add h0 (hi.trans hc)
      _ = 4 * (M * a) := by ring
  calc 9 * Nat.card (evDep Y ℓ0 U) ≤ 9 * (4 * (M * a)) := Nat.mul_le_mul_left _ hT
    _ = 4 * (M * (9 * a)) := by ring
    _ ≤ 4 * (M * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
    _ = 4 * M ^ 2 := by ring

end CFSG.LeanEval.Ore.GLCore
