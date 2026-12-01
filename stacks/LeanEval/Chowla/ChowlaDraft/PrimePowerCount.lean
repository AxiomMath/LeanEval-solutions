import Mathlib
import LeanEval.Chowla.ChowlaDraft.FiniteCounting

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! A square-root-scale bound for all proper powers of monic polynomials. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial BigOperators

variable (F : Type*) [Field F]

/-- Proper powers of positive-degree monic polynomials in a fixed degree. -/
def properMonicPowers (d : ℕ) : Set F[X] :=
  {f | ∃ (g : F[X]) (m : ℕ), g.Monic ∧ 0 < g.natDegree ∧ 2 ≤ m ∧
    f = g ^ m ∧ f.natDegree = d}

variable {F}

/-- Every proper power of degree `d` comes from one of `d` finite-degree strata. -/
theorem properMonicPowers_subset_iUnion (d : ℕ) :
    properMonicPowers F d ⊆ ⋃ i : Fin d,
      (fun g : F[X] ↦ g ^ ((i : ℕ) + 2)) ''
        {g : F[X] | g.Monic ∧ g.natDegree = d / ((i : ℕ) + 2)} := by
  rintro f ⟨g, m, hmonic, hpos, hm, rfl, hdegree⟩
  rw [Polynomial.natDegree_pow] at hdegree
  have hmd : m ≤ d := by
    calc
      m ≤ m * g.natDegree := Nat.le_mul_of_pos_right m hpos
      _ = d := hdegree
  have hindex : m - 2 < d := by omega
  have hexp : (⟨m - 2, hindex⟩ : Fin d).val + 2 = m := Nat.sub_add_cancel hm
  apply Set.mem_iUnion.mpr
  refine ⟨⟨m - 2, hindex⟩, g, ?_, ?_⟩
  · refine ⟨hmonic, ?_⟩
    rw [hexp, ← hdegree, Nat.mul_div_cancel_left _ (by omega : 0 < m)]
  · rw [hexp]

variable [Finite F]

/-- There are finitely many proper monic powers of any specified degree. -/
theorem finite_properMonicPowers (d : ℕ) : (properMonicPowers F d).Finite := by
  apply (Set.finite_iUnion (fun i : Fin d ↦
    (Set.finite_coe_iff.mp (finiteMonicNatDegree (F := F) (d / ((i : ℕ) + 2)))).image
      (fun g ↦ g ^ ((i : ℕ) + 2)))).subset
  exact properMonicPowers_subset_iUnion d

/-- Proper monic powers of degree `d` number at most `d * |F| ^ (d / 2)`. -/
theorem ncard_properMonicPowers_le (d : ℕ) :
    (properMonicPowers F d).ncard ≤ d * Nat.card F ^ (d / 2) := by
  classical
  let s (i : Fin d) : Set F[X] :=
    (fun g : F[X] ↦ g ^ ((i : ℕ) + 2)) ''
      {g : F[X] | g.Monic ∧ g.natDegree = d / ((i : ℕ) + 2)}
  have hs (i : Fin d) : (s i).Finite :=
    (Set.finite_coe_iff.mp (finiteMonicNatDegree (F := F) (d / ((i : ℕ) + 2)))).image _
  calc
    (properMonicPowers F d).ncard ≤ (⋃ i : Fin d, s i).ncard :=
      Set.ncard_le_ncard (properMonicPowers_subset_iUnion d) (Set.finite_iUnion hs)
    _ ≤ ∑ i : Fin d, (s i).ncard := Set.ncard_iUnion_le_of_fintype s
    _ ≤ ∑ _i : Fin d, Nat.card F ^ (d / 2) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (s i).ncard ≤ {g : F[X] | g.Monic ∧
            g.natDegree = d / ((i : ℕ) + 2)}.ncard := Set.ncard_image_le
              (Set.finite_coe_iff.mp (finiteMonicNatDegree (F := F) (d / ((i : ℕ) + 2))))
        _ = Nat.card F ^ (d / ((i : ℕ) + 2)) := by
          rw [← Nat.card_coe_set_eq]
          exact card_monic_natDegree _
        _ ≤ Nat.card F ^ (d / 2) := Nat.pow_le_pow_right Nat.card_pos
          (Nat.div_le_div_left (by omega) (by omega))
    _ = d * Nat.card F ^ (d / 2) := by simp

end ChowlaAndTwinPrimeOverFqT
