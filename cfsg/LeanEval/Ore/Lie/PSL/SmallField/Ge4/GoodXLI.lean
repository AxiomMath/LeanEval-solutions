module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.GoodXMax
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Tactic.ComputeDegree

/-!
`x, Tx, T²x` independent iff no nonzero polynomial of degree `< 3` kills `x`.
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem li3_iff (T : Module.End K V) (x : V) :
    LinearIndependent K ![x, T x, T (T x)] ↔
      ∀ g : K[X], g.degree < 3 → aeval T g x = 0 → g = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg hgx
    have hn : g.natDegree < 3 := by
      rcases eq_or_ne g 0 with rfl | h0
      · simp
      · exact (natDegree_lt_iff_degree_lt h0).2 hg
    rw [aeval_eq_sum_range' hn] at hgx
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      LinearMap.add_apply, LinearMap.smul_apply, pow_zero, pow_one, pow_two,
      Module.End.mul_apply, Module.End.one_apply] at hgx
    have := h ![g.coeff 0, g.coeff 1, g.coeff 2] (by
      simpa [Fin.sum_univ_three] using hgx)
    ext n
    rcases lt_or_ge n 3 with hn3 | hn3
    · interval_cases n
      · simpa using this 0
      · simpa using this 1
      · simpa using this 2
    · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hg (by exact_mod_cast hn3))]; simp
  · intro h c hc
    have hg := h (C (c 0) + C (c 1) * X + C (c 2) * X ^ 2) ?_ ?_
    · have e0 := congrArg (fun p => p.coeff 0) hg
      have e1 := congrArg (fun p => p.coeff 1) hg
      have e2 := congrArg (fun p => p.coeff 2) hg
      simp [coeff_C, coeff_X, coeff_X_pow] at e0 e1 e2
      intro i
      fin_cases i <;> simpa using ‹_›
    · compute_degree!
    · simpa [Fin.sum_univ_three, pow_two, add_assoc] using hc

end CFSG.LeanEval.Ore
