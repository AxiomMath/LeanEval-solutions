module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DerivativeFibers

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! Exact cardinalities of bounded polynomial derivative fibers. -/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]

/-- A strict degree bound on a `p`-th power divides the cutoff with upward rounding. -/
theorem degree_pth_pow_lt_iff (s : F[X]) (d : ℕ) :
    (s ^ p).degree < d ↔ s.degree < (d + p - 1) / p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  by_cases hs : s = 0
  · simp [hs, zero_pow hp.ne']
  · rw [← natDegree_lt_iff_degree_lt (pow_ne_zero _ hs), natDegree_pow,
      ← natDegree_lt_iff_degree_lt hs, Nat.lt_div_iff_mul_lt hp, mul_comm p]
    have hceil : d + p - 1 - (p - 1) = d := by omega
    rw [hceil]

variable [CharP F p]

/-- The bounded derivative fiber at `g` is parametrized by the smaller coefficient space. -/
noncomputable def boundedDerivativeFiberEquiv [PerfectRing F p]
    (d : ℕ) (g : F[X]) (hg : g.degree < d) :
    degreeLT F ((d + p - 1) / p) ≃
      {f : F[X] // f.degree < d ∧ derivative f = derivative g} :=
  Equiv.ofBijective (fun s ↦ ⟨g + s.val ^ p,
    lt_of_le_of_lt (degree_add_le _ _) (max_lt hg
      ((degree_pth_pow_lt_iff s.val d).mpr (mem_degreeLT.mp s.property))),
    by simp [derivative_pth_pow]⟩) (by
    constructor
    · intro s t h
      apply Subtype.ext
      apply frobenius_inj F[X] p
      exact add_left_cancel (congrArg Subtype.val h)
    · rintro ⟨f, hf, hder⟩
      obtain ⟨s, hs⟩ := (derivative_eq_iff_exists_add_pth_pow f g).mp hder
      have hsdeg : (s ^ p).degree < d := by
        have hd := lt_of_le_of_lt (degree_sub_le f g) (max_lt hf hg)
        rw [hs, add_sub_cancel_left] at hd
        exact hd
      exact ⟨⟨s, mem_degreeLT.mpr ((degree_pth_pow_lt_iff s d).mp hsdeg)⟩,
        Subtype.ext hs.symm⟩)

/-- Every nonempty derivative fiber below degree `d` has `|F| ^ ⌈d/p⌉` elements. -/
theorem card_bounded_derivative_fiber [Finite F]
    (d : ℕ) (g : F[X]) (hg : g.degree < d) :
    Nat.card {f : F[X] // f.degree < d ∧ derivative f = derivative g} =
      Nat.card F ^ ((d + p - 1) / p) := by
  rw [Nat.card_congr ((boundedDerivativeFiberEquiv d g hg).symm.trans
    (degreeLTEquiv F ((d + p - 1) / p)).toEquiv), Nat.card_fun, Nat.card_fin]

end ChowlaAndTwinPrimeOverFqT
