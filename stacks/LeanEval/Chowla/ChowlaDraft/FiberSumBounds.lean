import Mathlib
import LeanEval.Chowla.ChowlaDraft.MonicDerivativeFibers

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! A finite exceptional-set estimate for sums over monic derivative fibers. -/

namespace ChowlaAndTwinPrimeOverFqT

open scoped Polynomial BigOperators Classical

variable {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Trivial bounds on bad fibers and a uniform bound on good fibers control the total
monic-degree sum, with the exact common derivative-fiber cardinality. -/
theorem norm_tsum_monicDegree_le_exceptional_fibers (d : ℕ) (a : F[X] → ℤ)
    (ha : ∀ f, ‖a f‖ ≤ 1) (Bad : monicDerivativeSet F d → Prop) (B : ℝ)
    (hgood : ∀ v : monicDerivativeSet F d, ¬Bad v →
      ‖∑' s : Polynomial.degreeLT F ((d + p - 1) / p),
        a ((monicDerivativeRepresentative d v : F[X]) + (s : F[X]) ^ p)‖ ≤ B) :
    ‖∑' f : {f : F[X] // f.Monic ∧ f.natDegree = d}, a f.val‖ ≤
      (Nat.card {v : monicDerivativeSet F d // Bad v} : ℝ) *
        (Nat.card F : ℝ) ^ ((d + p - 1) / p) +
      (Nat.card {v : monicDerivativeSet F d // ¬Bad v} : ℝ) * B := by
  let := Fintype.ofFinite F
  let := Fintype.ofFinite (monicDerivativeSet F d)
  let := Fintype.ofEquiv (Fin ((d + p - 1) / p) → F)
    (Polynomial.degreeLTEquiv F ((d + p - 1) / p)).toEquiv.symm
  let S : monicDerivativeSet F d → ℤ := fun v =>
    ∑' s : Polynomial.degreeLT F ((d + p - 1) / p),
      a ((monicDerivativeRepresentative d v : F[X]) + (s : F[X]) ^ p)
  have hcard : Fintype.card (Polynomial.degreeLT F ((d + p - 1) / p)) =
      Nat.card F ^ ((d + p - 1) / p) := by
    rw [Fintype.card_congr (Polynomial.degreeLTEquiv F ((d + p - 1) / p)).toEquiv]
    simp [Nat.card_eq_fintype_card]
  have htriv (v : monicDerivativeSet F d) : ‖S v‖ ≤ (Nat.card F : ℝ) ^ ((d + p - 1) / p) := by
    dsimp [S]
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _s : Polynomial.degreeLT F ((d + p - 1) / p), (1 : ℝ) :=
        norm_sum_le_of_le _ (fun s _ => ha _)
      _ = _ := by simp [hcard]
  have hpw (v : monicDerivativeSet F d) : ‖S v‖ ≤
      if Bad v then (Nat.card F : ℝ) ^ ((d + p - 1) / p) else B := by
    split_ifs with h
    · exact htriv v
    · exact hgood v h
  rw [tsum_monicDegree_eq_tsum_derivative_fibers (p := p), tsum_fintype]
  change ‖∑ v, S v‖ ≤ _
  calc
    _ ≤ ∑ v, ‖S v‖ := norm_sum_le _ _
    _ ≤ ∑ v, if Bad v then (Nat.card F : ℝ) ^ ((d + p - 1) / p) else B :=
      Finset.sum_le_sum (fun v _ => hpw v)
    _ = _ := by
      rw [Finset.sum_ite]
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

end ChowlaAndTwinPrimeOverFqT
