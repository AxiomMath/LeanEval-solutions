module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbBaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.HilbFilt
public import StacksFrontier.RingTheory.HilbertFunction

set_option maxSynthPendingDepth 3

/-!
# Hilbert-function infrastructure for `K[x₀..x_m]/I`

The polynomial facts and the Hilbert polynomial / dimension theorem leaves.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Filter Polynomial

universe u

namespace KLOS.Chow.N1.Calc.Emb

attribute [local instance] MvPolynomial.gradedAlgebra

variable {m : ℕ}

/-- **Hilbert's theorem** (Stacks 00K1/00K3): the Hilbert function of a homogeneous quotient is
eventually a rational polynomial. -/
theorem exists_hilbPoly {K : Type u} [Field K] (I : Ideal (Poly m K)) (hI : IsHom I) :
    ∃ p : Polynomial ℚ, ∀ᶠ n : ℕ in atTop, (hilbFn I n : ℚ) = p.eval (n : ℚ) := by
  obtain ⟨r, a, ha⟩ :=
    Stacks.HilbertFunction.PolynomialQuotient.isNumericalPolynomialByNaturalArgs_hilbertFunction
      _ hI
  refine ⟨∑ i : Fin (r + 1), Polynomial.C (a i : ℚ) *
    Stacks.HilbertFunction.PolynomialQuotient.binomialPoly i, ?_⟩
  filter_upwards [ha] with t ht
  have ht' := congrArg (Int.cast : ℤ → ℚ) ht
  push_cast at ht'
  rw [hilbFn_eq_hilbertFunction, ht', Polynomial.eval_finset_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C,
    Stacks.HilbertFunction.PolynomialQuotient.binomialPoly_eval, Ring.choose_natCast, nsmul_eq_mul]
  push_cast
  ring

/-! ### Elementary polynomial facts -/

/-- Eventual nonnegativity over `ℕ` gives a nonnegative leading coefficient. -/
theorem leadingCoeff_nonneg_of_eventually_nonneg_nat (p : Polynomial ℚ)
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℚ)) : 0 ≤ p.leadingCoeff := by
  refine Stacks.HilbertFunction.PolynomialQuotient.leadingCoeff_nonneg_of_eventually_nonneg p ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N : ℤ)] with z hz
  have hz0 : (0 : ℤ) ≤ z := le_trans (by positivity) hz
  have := hN z.toNat (by omega)
  have e : ((z.toNat : ℕ) : ℚ) = (z : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hz0
  rwa [e] at this

/-- A rational polynomial of degree at most `k` taking integer values at large naturals has
`k! · coeff_k` an integer (the `k`-th forward difference).  Source: `IntersectionTheoryDraft/Ch01/HilbertPolynomial.lean`
(`Polynomial.exists_intCast_eq_factorial_mul_coeff`, the IntersectionTheory project, same licence). -/
theorem exists_intCast_eq_factorial_mul_coeff' {h : Polynomial ℚ} {k : ℕ} (hk : h.natDegree ≤ k)
    (hint : ∀ᶠ t : ℕ in atTop, ∃ m : ℤ, h.eval (t : ℚ) = m) :
    ∃ d : ℤ, (d : ℚ) = k.factorial * h.coeff k := by
  rcases hk.lt_or_eq with hlt | heq
  · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt hlt]; simp⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hint
  choose m hm using fun i : Fin (k + 1) ↦ hN (N + i) (Nat.le_add_right _ _)
  refine ⟨∑ i : Fin (k + 1), (-1) ^ (k - i) * (k.choose i : ℤ) * m i, ?_⟩
  subst heq
  have hΔ := congrFun (fwdDiff_iter_degree_eq_factorial h) (N : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at hΔ
  have hr : (h.leadingCoeff • (h.natDegree.factorial : ℚ → ℚ)) (N : ℚ) =
      h.natDegree.factorial * h.leadingCoeff := by
    simp [mul_comm]
  rw [coeff_natDegree, ← hr, ← hΔ, ← Fin.sum_univ_eq_sum_range]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hm i, zsmul_eq_mul]
  push_cast
  simp

/-- Every point of `ℙ^m` lies off some coordinate hyperplane (source: `IntersectionTheoryDraft`,
`exists_X_notMem_asHomogeneousIdeal`). -/
theorem exists_X_notMem {K : Type u} [Field K] (x : PS m K) :
    ∃ i : Fin (m + 1), (MvPolynomial.X i : Poly m K) ∉ x.asHomogeneousIdeal := by
  have hx : x ∈ (⨆ i : Fin (m + 1),
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)
        (MvPolynomial.X i)) := by
    rw [Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top K m]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  exact ⟨i, hi⟩

/-- A relevant prime has a nonzero graded piece in every degree. -/
theorem one_le_hilbFn {K : Type u} [Field K] (P : PS m K) (n : ℕ) :
    1 ≤ hilbFn P.asHomogeneousIdeal.toIdeal n := by
  obtain ⟨i, hi⟩ := exists_X_notMem P
  unfold hilbFn
  have hmem : (MvPolynomial.X i : Poly m K) ^ n ∈ Vt m n K := by
    have := (MvPolynomial.isHomogeneous_X K i).pow n
    simpa [Vt, MvPolynomial.mem_homogeneousSubmodule] using this
  have hne : quotPiece P.asHomogeneousIdeal.toIdeal n ≠ ⊥ := by
    intro h
    have hm : Ideal.Quotient.mk P.asHomogeneousIdeal.toIdeal ((MvPolynomial.X i : Poly m K) ^ n) ∈
        quotPiece P.asHomogeneousIdeal.toIdeal n := ⟨_, hmem, rfl⟩
    rw [h, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hm
    exact hi (Ideal.IsPrime.mem_of_pow_mem (show P.asHomogeneousIdeal.toIdeal.IsPrime from P.isPrime) n hm)
  exact Submodule.one_le_finrank_iff.2 hne

/-- Polynomials agreeing at all large naturals are equal. -/
theorem poly_eq_of_eventually_eval_eq {f g : Polynomial ℚ}
    (h : ∀ᶠ n : ℕ in atTop, f.eval (n : ℚ) = g.eval (n : ℚ)) : f = g := by
  refine Polynomial.eq_of_infinite_eval_eq f g ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  obtain ⟨t, ht⟩ := exists_nat_gt (max B N)
  have htN : N ≤ t := by exact_mod_cast (le_max_right B N).trans ht.le
  have := hB (show (t : ℚ) ∈ _ from hN t htN)
  linarith [le_max_left B (N : ℚ)]

end KLOS.Chow.N1.Calc.Emb

end
