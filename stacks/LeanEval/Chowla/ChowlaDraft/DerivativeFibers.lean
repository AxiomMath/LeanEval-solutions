module

public import Mathlib

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Polynomial derivative fibers in positive characteristic

The kernel of the derivative consists of `p`-th powers over a perfect field of
characteristic `p`. Every finite field satisfies the needed perfectness instance.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial

variable {F : Type*} [Field F] {p : ℕ} [CharP F p]

/-- Adding a `p`-th power does not change a polynomial's derivative. -/
theorem derivative_pth_pow (s : F[X]) : derivative (s ^ p) = 0 := by
  simp [derivative_pow]

variable [Fact p.Prime]

section Perfect

variable [PerfectRing F p]

/-- Over a perfect field, zero derivative is equivalent to being a `p`-th power. -/
theorem derivative_eq_zero_iff_exists_pth_pow (f : F[X]) :
    derivative f = 0 ↔ ∃ s : F[X], f = s ^ p := by
  constructor
  · intro hf
    refine ⟨(contract p f).map (frobeniusEquiv F p).symm, ?_⟩
    rw [← polynomial_expand_eq, expand_contract p hf (Fact.out : p.Prime).ne_zero]
  · rintro ⟨s, rfl⟩
    exact derivative_pth_pow s

/-- A derivative fiber is a translate of the `p`-th powers. -/
theorem derivative_eq_iff_exists_add_pth_pow (f g : F[X]) :
    derivative f = derivative g ↔ ∃ s : F[X], f = g + s ^ p := by
  rw [← sub_eq_zero, ← derivative_sub, derivative_eq_zero_iff_exists_pth_pow]
  exact exists_congr fun s ↦ by rw [sub_eq_iff_eq_add, add_comm]

/-- The parameter of a derivative fiber is unique. -/
theorem derivative_eq_iff_existsUnique_add_pth_pow (f g : F[X]) :
    derivative f = derivative g ↔ ∃! s : F[X], f = g + s ^ p := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (derivative_eq_iff_exists_add_pth_pow f g).mp h
    refine ⟨s, hs, fun t ht ↦ ?_⟩
    apply frobenius_inj F[X] p
    exact add_left_cancel (ht.symm.trans hs)
  · rintro ⟨s, hs, _⟩
    exact (derivative_eq_iff_exists_add_pth_pow f g).mpr ⟨s, hs⟩

/-- Every nonempty derivative fiber is parametrized by the polynomial ring. -/
noncomputable def derivativeFiberEquiv (g : F[X]) :
    F[X] ≃ {f : F[X] // derivative f = derivative g} :=
  Equiv.ofBijective (fun s ↦ ⟨g + s ^ p, by simp [derivative_pth_pow]⟩) (by
    constructor
    · intro s t h
      apply frobenius_inj F[X] p
      exact add_left_cancel (congrArg Subtype.val h)
    · rintro ⟨f, hf⟩
      obtain ⟨s, hs⟩ := (derivative_eq_iff_exists_add_pth_pow f g).mp hf
      exact ⟨s, Subtype.ext hs.symm⟩)

/-- The parameter in a bounded-degree derivative fiber has the expected degree bound. -/
theorem exists_add_pth_pow_natDegree_le {f g : F[X]} {d : ℕ}
    (h : derivative f = derivative g) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    ∃ s : F[X], f = g + s ^ p ∧ s.natDegree ≤ d / p := by
  obtain ⟨s, hs⟩ := (derivative_eq_iff_exists_add_pth_pow f g).mp h
  refine ⟨s, hs, ?_⟩
  apply (Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos).mpr
  have hd : (f - g).natDegree ≤ d := by
    simpa using natDegree_sub_le_of_le hf hg
  rw [hs, add_sub_cancel_left, natDegree_pow, mul_comm] at hd
  exact hd

end Perfect

/-- The fiber description needs no extra perfectness assumption for a finite field. -/
theorem derivative_eq_iff_exists_add_pth_pow_finite [Finite F] (f g : F[X]) :
    derivative f = derivative g ↔ ∃ s : F[X], f = g + s ^ p :=
  derivative_eq_iff_exists_add_pth_pow f g

end ChowlaAndTwinPrimeOverFqT
