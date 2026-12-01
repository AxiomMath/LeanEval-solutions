import Mathlib
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletSeries
import LeanEval.Chowla.ChowlaDraft.ReciprocalMonicShell

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Nonprincipal polynomial Dirichlet series have finite support. -/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section
/-- Constant-one complex polynomials factor into normalized linear factors.
The inverse roots here are algebraic parameters, with no norm assertion. -/
theorem complex_polynomial_eq_prod_one_sub {p : ℂ[X]} (hp : p.coeff 0 = 1) :
    p = (p.roots.map (fun r => 1 - Polynomial.C r⁻¹ * X)).prod := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hroot (r : ℂ) (hr : r ∈ p.roots) : r ≠ 0 := by
    intro hz
    have he := (Polynomial.mem_roots hp0).mp hr
    rw [Polynomial.IsRoot, hz, ← Polynomial.coeff_zero_eq_eval_zero, hp] at he
    exact one_ne_zero he
  have hfac (r : ℂ) (hr : r ≠ 0) :
      (X - Polynomial.C r : ℂ[X]) = Polynomial.C (-r) * (1 - Polynomial.C r⁻¹ * X) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul,
      mul_inv_cancel₀ hr]
    simp only [Polynomial.C_neg, map_one]
    ring
  have hprod (t : Multiset ℂ) (ht : ∀ r ∈ t, r ≠ 0) :
      (t.map (fun r => X - Polynomial.C r)).prod =
      Polynomial.C ((t.map (fun r => -r)).prod) *
        (t.map (fun r => 1 - Polynomial.C r⁻¹ * X)).prod := by
    induction t using Multiset.induction_on with
    | empty => simp
    | @cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.C_mul]
      rw [hfac a (ht a (by simp)), ih (fun r hr => ht r (by simp [hr]))]
      ring
  have he : p.leadingCoeff * (p.roots.map (fun r => -r)).prod = 1 := by
    have he := (IsAlgClosed.splits p).eval_eq_prod_roots 0
    simpa only [← Polynomial.coeff_zero_eq_eval_zero, hp, zero_sub] using he.symm
  calc
    p = Polynomial.C p.leadingCoeff * (p.roots.map (fun r => X - Polynomial.C r)).prod :=
      (IsAlgClosed.splits p).eq_prod_roots
    _ = _ := by rw [hprod p.roots hroot, ← mul_assoc, ← Polynomial.C_mul, he, map_one, one_mul]

/-- A finite-index form of normalized complex factorization, with an exact degree bound. -/
theorem exists_complex_polynomial_prod_one_sub {p : ℂ[X]} (hp : p.coeff 0 = 1) :
    ∃ r : ℕ, r ≤ p.natDegree ∧ ∃ α : Fin r → ℂ,
      p = ∏ i, (1 - Polynomial.C (α i) * X) ∧
      ∀ i, ∃ z ∈ p.roots, α i = z⁻¹ := by
  let t := p.roots.toList
  refine ⟨t.length, ?_, (fun i => (t.get i)⁻¹), ?_, ?_⟩
  · simpa only [t, Multiset.length_toList] using Polynomial.card_roots' p
  · rw [complex_polynomial_eq_prod_one_sub hp, ← List.prod_ofFn]
    change (p.roots.map (fun r => 1 - Polynomial.C r⁻¹ * X)).prod =
      (List.ofFn (fun i : Fin t.length => 1 - Polynomial.C (t.get i)⁻¹ * X)).prod
    change _ = (List.ofFn ((fun r : ℂ => 1 - Polynomial.C r⁻¹ * X) ∘ t.get)).prod
    rw [← List.map_ofFn, List.ofFn_get]
    change _ = (Multiset.map (fun r => 1 - Polynomial.C r⁻¹ * X) (t : Multiset ℂ)).prod
    simp only [t, Multiset.coe_toList]
  · intro i
    exact ⟨t.get i, Multiset.mem_toList.mp (List.get_mem t i), rfl⟩

/-- Any separately supplied bound on inverse actual roots transfers to the factors. -/
theorem exists_complex_polynomial_prod_one_sub_of_root_bound {p : ℂ[X]}
    (hp : p.coeff 0 = 1) {R : ℝ} (hR : ∀ z ∈ p.roots, ‖z⁻¹‖ ≤ R) :
    ∃ r : ℕ, r ≤ p.natDegree ∧ ∃ α : Fin r → ℂ,
      p = ∏ i, (1 - Polynomial.C (α i) * X) ∧ ∀ i, ‖α i‖ ≤ R := by
  obtain ⟨r,hr,α,hprod,hα⟩ := exists_complex_polynomial_prod_one_sub hp
  refine ⟨r,hr,α,hprod,fun i => ?_⟩
  obtain ⟨z,hz,he⟩ := hα i
  rw [he]
  exact hR z hz

variable {F : Type*} [Field F] [Finite F]

/-- A nonprincipal residue character has zero sum on every sufficiently long monic shell. -/
theorem polynomial_dirichlet_degree_sum_eq_zero {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) {j : ℕ} (hj : C.natDegree ≤ j) :
    (∑' f : MonicDegree F j, χ (AdjoinRoot.mk C f.val)) = 0 := by
  let : Finite (AdjoinRoot C) := finite_quotient_span_polynomial hC.ne_zero
  let := Fintype.ofFinite (AdjoinRoot C)
  rw [tsum_monic_residue_weight_eq hC hj χ, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-- A monic modulus with a nonprincipal character has positive degree. -/
theorem natDegree_pos_of_nonprincipal_mulChar {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) : 0 < C.natDegree := by
  by_contra hn
  have hz := polynomial_dirichlet_degree_sum_eq_zero hC hχ (Nat.le_of_not_gt hn)
  rw [tsum_monicDegree_zero_complex (fun f : F[X] => χ (AdjoinRoot.mk C f)),
    map_one, MulChar.map_one] at hz
  exact one_ne_zero hz

/-- Degree-zero monic moduli admit only the principal multiplicative character. -/
theorem mulChar_eq_one_of_monic_natDegree_zero {C : F[X]} (hC : C.Monic)
    (hdeg : C.natDegree = 0) (χ : MulChar (AdjoinRoot C) ℂ) : χ = 1 := by
  by_contra hn
  have hh := natDegree_pos_of_nonprincipal_mulChar hC hn
  omega

/-- The finite truncation polynomial attached to the actual Dirichlet series. -/
def polynomialDirichletPolynomial (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) : ℂ[X] :=
  PowerSeries.trunc C.natDegree (polynomialDirichletSeries C χ)

omit [Finite F] in
/-- Its coefficient formula is the literal truncated character sum. -/
theorem coeff_polynomialDirichletPolynomial (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) (j : ℕ) :
    (polynomialDirichletPolynomial C χ).coeff j =
      if j < C.natDegree then ∑' f : MonicDegree F j, χ (AdjoinRoot.mk C f.val) else 0 := by
  rw [polynomialDirichletPolynomial, PowerSeries.coeff_trunc, coeff_polynomialDirichletSeries]

/-- Nonprincipal Dirichlet series equal the actual finite truncation polynomial. -/
theorem polynomialDirichletSeries_eq_polynomial {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) :
    polynomialDirichletSeries C χ = (polynomialDirichletPolynomial C χ : PowerSeries ℂ) := by
  ext j
  rw [Polynomial.coeff_coe, coeff_polynomialDirichletPolynomial, coeff_polynomialDirichletSeries]
  by_cases hj : j < C.natDegree
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj, polynomial_dirichlet_degree_sum_eq_zero hC hχ (le_of_not_gt hj)]

/-- Every coefficient of the nonprincipal L-polynomial is the original character sum. -/
theorem coeff_polynomialDirichletPolynomial_of_nonprincipal {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) (j : ℕ) :
    (polynomialDirichletPolynomial C χ).coeff j =
      ∑' f : MonicDegree F j, χ (AdjoinRoot.mk C f.val) := by
  rw [← Polynomial.coeff_coe, ← polynomialDirichletSeries_eq_polynomial hC hχ,
    coeff_polynomialDirichletSeries]

/-- Its constant coefficient is one, including constant L-polynomials. -/
theorem coeff_zero_polynomialDirichletPolynomial {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) :
    (polynomialDirichletPolynomial C χ).coeff 0 = 1 := by
  rw [coeff_polynomialDirichletPolynomial_of_nonprincipal hC hχ,
    tsum_monicDegree_zero_complex (fun f : F[X] => χ (AdjoinRoot.mk C f)), map_one, MulChar.map_one]

/-- A nonprincipal L-polynomial is never zero. -/
theorem polynomialDirichletPolynomial_ne_zero {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) : polynomialDirichletPolynomial C χ ≠ 0 := by
  intro hz
  have hh := coeff_zero_polynomialDirichletPolynomial hC hχ
  simp [hz] at hh

omit [Finite F] in
/-- Truncation gives the strict polynomial degree bound, even before nonprincipality. -/
theorem degree_polynomialDirichletPolynomial_lt (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) :
    (polynomialDirichletPolynomial C χ).degree < (C.natDegree : WithBot ℕ) :=
  PowerSeries.degree_trunc_lt _ _

/-- The nonzero L-polynomial has natural degree at most degC minus one. -/
theorem natDegree_polynomialDirichletPolynomial_lt {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) :
    (polynomialDirichletPolynomial C χ).natDegree < C.natDegree :=
  (Polynomial.natDegree_lt_iff_degree_lt (polynomialDirichletPolynomial_ne_zero hC hχ)).mpr
    (degree_polynomialDirichletPolynomial_lt C χ)

/-- Algebraic normalized factorization with fewer factors than the modulus degree.
The factors are inverse actual roots; no size estimate is included. -/
theorem polynomialDirichletPolynomial_factorization {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) :
    ∃ r : ℕ, r ≤ C.natDegree - 1 ∧ ∃ α : Fin r → ℂ,
      polynomialDirichletPolynomial C χ = ∏ i, (1 - Polynomial.C (α i) * X) ∧
      ∀ i, ∃ z ∈ (polynomialDirichletPolynomial C χ).roots, α i = z⁻¹ := by
  obtain ⟨r,hr,α,hprod,hα⟩ := exists_complex_polynomial_prod_one_sub
    (coeff_zero_polynomialDirichletPolynomial hC hχ)
  have hd := natDegree_polynomialDirichletPolynomial_lt hC hχ
  exact ⟨r,by omega,α,hprod,hα⟩

/-- A separately supplied inverse-root bound passes to a normalized L-factorization. -/
theorem polynomialDirichletPolynomial_factorization_of_root_bound {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) {R : ℝ}
    (hR : ∀ z ∈ (polynomialDirichletPolynomial C χ).roots, ‖z⁻¹‖ ≤ R) :
    ∃ r : ℕ, r ≤ C.natDegree - 1 ∧ ∃ α : Fin r → ℂ,
      polynomialDirichletPolynomial C χ = ∏ i, (1 - Polynomial.C (α i) * X) ∧
      ∀ i, ‖α i‖ ≤ R := by
  obtain ⟨r,hr,α,hprod,hα⟩ := exists_complex_polynomial_prod_one_sub_of_root_bound
    (coeff_zero_polynomialDirichletPolynomial hC hχ) hR
  have hd := natDegree_polynomialDirichletPolynomial_lt hC hχ
  exact ⟨r,by omega,α,hprod,hα⟩

end
end ChowlaAndTwinPrimeOverFqT
