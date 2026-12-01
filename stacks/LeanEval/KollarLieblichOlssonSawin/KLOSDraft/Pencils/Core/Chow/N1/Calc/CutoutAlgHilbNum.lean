module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Data.Rat.Star
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Numerical lemmas for the Hilbert-function comparison

Dimension of the homogeneous components of a polynomial ring, the binomial polynomial
`T ↦ C(T + d, d)`, and the asymptotic comparison of eventually-ordered rational polynomials.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Chow.N1.Calc.Emb.Hilb

open Polynomial

/-- The dimension of the degree-`j` forms in `n` variables is `C(n + j - 1, j)`. -/
theorem finrank_homog (K : Type u) [Field K] (n j : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K j) = (n + j - 1).choose j := by
  classical
  have h1 : ({d : Fin n →₀ ℕ | d.degree = j} : Set (Fin n →₀ ℕ)) =
      ↑(Finset.univ.finsuppAntidiag j : Finset (Fin n →₀ ℕ)) := by
    ext d
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported, h1]
  rw [(AddMonoidAlgebra.supportedEquivFinsupp (S := K) (R := K)
    (↑(Finset.univ.finsuppAntidiag j : Finset (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ))).finrank_eq]
  rw [Module.finrank_finsupp_self]
  simp [Finset.card_finsuppAntidiag_nat_eq_choose]

/-- The polynomial `T ↦ C(T + d, d)`. -/
def binomPoly (d : ℕ) : ℚ[X] :=
  C (1 / (d.factorial : ℚ)) * (ascPochhammer ℚ d).comp (X + C 1)

theorem binomPoly_eval (d j : ℕ) : (binomPoly d).eval (j : ℚ) = ((j + d).choose d : ℚ) := by
  have h : (ascPochhammer ℚ d).eval ((j : ℚ) + 1) = (((j + d).descFactorial d : ℕ) : ℚ) := by
    have h1 := ascPochhammer_nat_eq_descFactorial (j + 1) d
    have h2 : j + 1 + d - 1 = j + d := by omega
    rw [h2] at h1
    rw [← h1]
    have := ascPochhammer_eval_cast (S := ℚ) d (j + 1)
    push_cast at this ⊢
    exact this.symm
  simp only [binomPoly, eval_mul, eval_C, eval_comp, eval_add, eval_X]
  rw [h, Nat.descFactorial_eq_factorial_mul_choose]
  have : (d.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem binomPoly_natDegree (d : ℕ) : (binomPoly d).natDegree = d := by
  have h : (1 / (d.factorial : ℚ)) ≠ 0 := by positivity
  rw [binomPoly, natDegree_C_mul h, natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C]
  simp

theorem binomPoly_coeff (d : ℕ) : (binomPoly d).coeff d = 1 / (d.factorial : ℚ) := by
  have hm : ((ascPochhammer ℚ d).comp (X + C 1)).Monic :=
    (monic_ascPochhammer ℚ d).comp (monic_X_add_C 1) (by simp)
  have hn : ((ascPochhammer ℚ d).comp (X + C 1)).natDegree = d := by
    rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C]; simp
  rw [binomPoly, coeff_C_mul]
  have := hm.coeff_natDegree
  rw [hn] at this
  rw [this, mul_one]

/-- Sum of shifts of the binomial polynomial. -/
def shiftSum (d : ℕ) {N : ℕ} (a : Fin N → ℕ) : ℚ[X] :=
  ∑ i, (binomPoly d).comp (X - C (a i : ℚ))

theorem comp_shift_natDegree (d : ℕ) (c : ℚ) :
    ((binomPoly d).comp (X - C c)).natDegree = d := by
  rw [natDegree_comp, binomPoly_natDegree, natDegree_X_sub_C]; simp

theorem shiftSum_natDegree_le (d : ℕ) {N : ℕ} (a : Fin N → ℕ) : (shiftSum d a).natDegree ≤ d := by
  unfold shiftSum
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (comp_shift_natDegree d _).le

theorem shiftSum_coeff (d : ℕ) {N : ℕ} (a : Fin N → ℕ) :
    (shiftSum d a).coeff d = (N : ℚ) / (d.factorial : ℚ) := by
  unfold shiftSum
  rw [finset_sum_coeff]
  have : ∀ i : Fin N, ((binomPoly d).comp (X - C (a i : ℚ))).coeff d = 1 / (d.factorial : ℚ) := by
    intro i
    have h1 := comp_shift_natDegree d (a i : ℚ)
    have h2 : ((binomPoly d).comp (X - C (a i : ℚ))).leadingCoeff = 1 / (d.factorial : ℚ) := by
      rw [leadingCoeff_comp (by rw [natDegree_X_sub_C]; simp), leadingCoeff_X_sub_C, one_pow,
        mul_one, leadingCoeff, binomPoly_natDegree, binomPoly_coeff]
    rw [← h2, leadingCoeff, h1]
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem shiftSum_eval (d : ℕ) {N : ℕ} (a : Fin N → ℕ) (k : ℕ) (hk : ∀ i, a i ≤ k) :
    (shiftSum d a).eval (k : ℚ) = ∑ i, (((k - a i) + d).choose d : ℚ) := by
  unfold shiftSum
  rw [eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_comp, eval_sub, eval_X, eval_C, ← Nat.cast_sub (hk i), binomPoly_eval]

theorem eventually_pos (r : ℚ[X]) (d : ℕ) (h0 : 0 < r.coeff d) (hd : r.natDegree ≤ d) :
    ∀ᶠ k : ℕ in Filter.atTop, 0 < r.eval (k : ℚ) := by
  have hn : r.natDegree = d := le_antisymm hd (le_natDegree_of_ne_zero h0.ne')
  have hl : 0 < r.leadingCoeff := by rw [leadingCoeff, hn]; exact h0
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · rw [eq_C_of_natDegree_eq_zero hn]
    refine Filter.Eventually.of_forall fun k => ?_
    simpa [leadingCoeff, hn] using hl
  · have hdeg : 0 < r.degree := by
      rw [degree_eq_natDegree (by rintro rfl; simp at h0), hn]; exact_mod_cast hpos
    have := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg r hdeg hl.le).comp
      tendsto_natCast_atTop_atTop
    exact this.eventually_gt_atTop 0

/-- If `p ≤ R` eventually on the naturals then `coeff_d p ≤ coeff_d R` (given degree bounds). -/
theorem false_of_ev_le (p R : ℚ[X]) (d : ℕ) (hp : p.natDegree ≤ d) (hR : R.natDegree ≤ d)
    (hc : R.coeff d < p.coeff d) (h : ∀ᶠ k : ℕ in Filter.atTop, p.eval (k : ℚ) ≤ R.eval (k : ℚ)) :
    False := by
  have h1 := eventually_pos (p - R) d (by rw [coeff_sub]; linarith)
    ((natDegree_sub_le _ _).trans (max_le hp hR))
  obtain ⟨k, hk1, hk2⟩ := (h1.and h).exists
  rw [eval_sub] at hk1
  linarith

end KLOS.Chow.N1.Calc.Emb.Hilb

end
