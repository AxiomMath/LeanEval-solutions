import Mathlib
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletPolynomial

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! The factor 1-X for even nonprincipal polynomial Dirichlet characters. -/

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} [Field F]

/-- Monic polynomials strictly below a natural degree cutoff. -/
abbrev EvenMonicLT (F : Type*) [Field F] (n : ℕ) :=
  {f : F[X] // f.Monic ∧ f.natDegree < n}

/-- The monic bounded carrier is exactly the disjoint union of its degree shells. -/
def evenMonicLTEquivSigma (n : ℕ) :
    EvenMonicLT F n ≃ Σ j : Fin n, MonicDegree F j.val where
  toFun f := ⟨⟨f.val.natDegree,f.property.2⟩,⟨f.val,f.property.1,rfl⟩⟩
  invFun f := ⟨f.2.val,f.2.property.1,by rw [f.2.property.2]; exact f.1.isLt⟩
  left_inv f := rfl
  right_inv f := by
    rcases f with ⟨⟨j,hj⟩,⟨f,hm,hd⟩⟩
    change f.natDegree = j at hd
    subst j
    rfl

/-- Scalar times monic is a bounded nonzero polynomial. -/
def scalarEvenMonicLT (n : ℕ) (u : Fˣ × EvenMonicLT F n) :
    {f : degreeLT F n // f.val ≠ 0} := by
  have h0 : Polynomial.C (u.1 : F)*u.2.val ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr u.1.ne_zero) u.2.property.1.ne_zero
  exact ⟨⟨Polynomial.C (u.1 : F)*u.2.val,
    mem_degreeLT.mpr ((natDegree_lt_iff_degree_lt h0).mp
      (by rw [natDegree_C_mul u.1.ne_zero]; exact u.2.property.2))⟩,h0⟩

/-- The scalar is recovered from the leading coefficient, then the monic factor is unique. -/
theorem scalarEvenMonicLT_injective (n : ℕ) : Function.Injective (scalarEvenMonicLT (F := F) n) := by
  intro a b h
  have hp := congrArg (fun f : {f : degreeLT F n // f.val ≠ 0} => f.val.val) h
  change Polynomial.C (a.1 : F)*a.2.val = Polynomial.C (b.1 : F)*b.2.val at hp
  have hl := congrArg Polynomial.leadingCoeff hp
  have hu : a.1=b.1 := Units.ext (by
    simpa only [leadingCoeff_mul,leadingCoeff_C,a.2.property.1.leadingCoeff,b.2.property.1.leadingCoeff,mul_one] using hl)
  refine Prod.ext hu (Subtype.ext ?_)
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr a.1.ne_zero)
  simpa only [←hu] using hp

/-- Every bounded nonzero polynomial admits its leading-coefficient normalization. -/
theorem scalarEvenMonicLT_surjective (n : ℕ) : Function.Surjective (scalarEvenMonicLT (F := F) n) := by
  rintro ⟨⟨f,hf⟩,hf0⟩
  have hl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hdeg : (f*Polynomial.C f.leadingCoeff⁻¹).natDegree < n := by
    rw [natDegree_mul_leadingCoeff_inv f hf0]
    exact (natDegree_lt_iff_degree_lt hf0).mpr (mem_degreeLT.mp hf)
  refine ⟨(Units.mk0 f.leadingCoeff hl,
    ⟨f*Polynomial.C f.leadingCoeff⁻¹,monic_mul_leadingCoeff_inv hf0,hdeg⟩), ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change Polynomial.C f.leadingCoeff*(f*Polynomial.C f.leadingCoeff⁻¹)=f
  calc
    _ = f*(Polynomial.C f.leadingCoeff*Polynomial.C f.leadingCoeff⁻¹) := by ring
    _ = f := by rw [←Polynomial.C_mul,mul_inv_cancel₀ hl,map_one,mul_one]

/-- The exact scalar-times-monic decomposition, with zero excluded on the other side. -/
def scalarEvenMonicLTEquiv (n : ℕ) :
    Fˣ × EvenMonicLT F n ≃ {f : degreeLT F n // f.val ≠ 0} :=
  Equiv.ofBijective (scalarEvenMonicLT n)
    ⟨scalarEvenMonicLT_injective n,scalarEvenMonicLT_surjective n⟩

variable [Finite F]

/-- The type of even monic polynomials of degree below `n` is finite. -/
instance evenMonicLTFinite (n : ℕ) : Finite (EvenMonicLT F n) :=
  Finite.of_equiv (Σ j : Fin n, MonicDegree F j.val) (evenMonicLTEquivSigma n).symm

/-- Finite monic sums reindex exactly by degree. -/
theorem tsum_evenMonicLT_eq_sum_range (n : ℕ) (w : F[X] → ℂ) :
    (∑' f : EvenMonicLT F n, w f.val) =
      ∑ j ∈ Finset.range n, ∑' f : MonicDegree F j, w f.val := by
  let : ∀ j, Fintype (MonicDegree F j) := fun j => Fintype.ofFinite _
  calc
    _ = ∑' f : Σ j : Fin n, MonicDegree F j.val, w f.2.val :=
      (evenMonicLTEquivSigma n).tsum_eq (fun f => w f.2.val)
    _ = ∑ j : Fin n, ∑' f : MonicDegree F j.val, w f.val := by
      simp only [tsum_fintype,Fintype.sum_sigma]
    _ = _ := Fin.sum_univ_eq_sum_range (fun j => ∑' f : MonicDegree F j, w f.val) n

/-- A scalar-invariant weight vanishing at zero is a unit count times its monic sum. -/
theorem tsum_degreeLT_scale_invariant (n : ℕ) (w : F[X] → ℂ) (h0 : w 0 = 0)
    (hscale : ∀ u : Fˣ, ∀ f : F[X], w (Polynomial.C (u : F)*f) = w f) :
    (∑' f : degreeLT F n, w f.val) =
      (Nat.card Fˣ : ℂ) * ∑ j ∈ Finset.range n, ∑' f : MonicDegree F j, w f.val := by
  let : Finite (degreeLT F n) :=
    Finite.of_equiv (Fin n → F) (degreeLTEquiv F n).toEquiv.symm
  let := Fintype.ofFinite (degreeLT F n)
  let := Fintype.ofFinite (EvenMonicLT F n)
  let := Fintype.ofFinite Fˣ
  calc
    _ = ∑' f : {f : degreeLT F n // f.val ≠ 0}, w f.val.val := by
      symm
      apply tsum_subtype_eq_of_support_subset (f := fun f : degreeLT F n => w f.val)
        (s := {f : degreeLT F n | f.val ≠ 0})
      intro f hf hf0
      exact hf (by change w f.val = 0; rw [hf0,h0])
    _ = ∑' u : Fˣ × EvenMonicLT F n, w (Polynomial.C (u.1 : F)*u.2.val) :=
      ((scalarEvenMonicLTEquiv n).tsum_eq (fun f => w f.val.val)).symm
    _ = (Nat.card Fˣ : ℂ) * ∑' f : EvenMonicLT F n, w f.val := by
      simp only [tsum_fintype,Fintype.sum_prod_type,hscale,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ = _ := by rw [tsum_evenMonicLT_eq_sum_range]

omit [Finite F] in
/-- Evaluation at one is exactly the sum of the short monic character coefficients. -/
theorem eval_one_polynomialDirichletPolynomial (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) :
    (polynomialDirichletPolynomial C χ).eval 1 =
      ∑ j ∈ Finset.range C.natDegree, ∑' f : MonicDegree F j, χ (AdjoinRoot.mk C f.val) := by
  change Polynomial.eval₂ (RingHom.id ℂ) 1
    (PowerSeries.trunc C.natDegree (polynomialDirichletSeries C χ)) = _
  rw [PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [RingHom.id_apply,one_pow,mul_one,coeff_polynomialDirichletSeries]

/-- Even nonprincipal characters give the trivial zero of the L-polynomial at one. -/
theorem even_polynomialDirichletPolynomial_eval_one {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1) :
    (polynomialDirichletPolynomial C χ).eval 1 = 0 := by
  let : Finite (AdjoinRoot C) := finite_quotient_span_polynomial hC.ne_zero
  let := Fintype.ofFinite (AdjoinRoot C)
  let : Nontrivial (AdjoinRoot C) := (AdjoinRoot.nontrivial_iff_of_monic hC).mpr (by
    rw [degree_eq_natDegree hC.ne_zero]
    exact_mod_cast natDegree_pos_of_nonprincipal_mulChar hC hχ)
  have hsum : (∑' f : degreeLT F C.natDegree, χ (AdjoinRoot.mk C f.val)) = 0 := by
    calc
      _ = ∑' x : AdjoinRoot C, χ x := (AdjoinRoot.degreeLTEquiv hC).toEquiv.tsum_eq χ
      _ = 0 := by rw [tsum_fintype,MulChar.sum_eq_zero_of_ne_one hχ]
  rw [tsum_degreeLT_scale_invariant C.natDegree
    (fun f => χ (AdjoinRoot.mk C f)) (by rw [map_zero,MulChar.map_zero])
    (fun u f => by rw [map_mul,map_mul,heven u u.ne_zero,one_mul])] at hsum
  have hq : (Nat.card Fˣ : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Fˣ)).ne'
  rw [eval_one_polynomialDirichletPolynomial]
  exact (mul_eq_zero.mp hsum).resolve_left hq

/-- The even Dirichlet polynomial with the trivial factor removed. -/
def evenDirichletPolynomial (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) : ℂ[X] :=
  polynomialDirichletPolynomial C χ / (1-X)

private theorem one_sub_X_ne_zero_complex : (1-X : ℂ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℂ[X] => p.coeff 1) h
  norm_num [coeff_one] at this

private theorem natDegree_one_sub_X_complex : (1-X : ℂ[X]).natDegree = 1 := by
  have h : (1-X : ℂ[X]) = -(X-Polynomial.C 1) := by simp
  rw [h,natDegree_neg,natDegree_X_sub_C]

/-- Exact removal of the trivial zero for an even nonprincipal character. -/
theorem polynomialDirichletPolynomial_eq_one_sub_X_mul_even {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1) :
    polynomialDirichletPolynomial C χ = (1-X)*evenDirichletPolynomial C χ := by
  have hd : X-Polynomial.C (1 : ℂ) ∣ polynomialDirichletPolynomial C χ :=
    dvd_iff_isRoot.mpr (even_polynomialDirichletPolynomial_eval_one hC hχ heven)
  have hd' : (1-X : ℂ[X]) ∣ polynomialDirichletPolynomial C χ := by
    have h : (1-X : ℂ[X]) = -(X-Polynomial.C 1) := by simp
    rw [h,neg_dvd]
    exact hd
  exact (EuclideanDomain.mul_div_cancel' one_sub_X_ne_zero_complex hd').symm

/-- Removing the trivial factor preserves normalization at zero. -/
theorem coeff_zero_evenDirichletPolynomial {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1) :
    (evenDirichletPolynomial C χ).coeff 0 = 1 := by
  have h := congrArg (fun p : ℂ[X] => p.coeff 0)
    (polynomialDirichletPolynomial_eq_one_sub_X_mul_even hC hχ heven)
  simpa [mul_coeff_zero,coeff_zero_polynomialDirichletPolynomial hC hχ] using h.symm

/-- The residual even polynomial is nonzero. -/
theorem evenDirichletPolynomial_ne_zero {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1) :
    evenDirichletPolynomial C χ ≠ 0 := by
  intro h
  have hc := coeff_zero_evenDirichletPolynomial hC hχ heven
  rw [h,coeff_zero] at hc
  exact zero_ne_one hc

/-- The residual degree is exactly one less than the original L degree. -/
theorem natDegree_polynomialDirichletPolynomial_eq_even_add_one {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1) :
    (polynomialDirichletPolynomial C χ).natDegree =
      (evenDirichletPolynomial C χ).natDegree + 1 := by
  rw [polynomialDirichletPolynomial_eq_one_sub_X_mul_even hC hχ heven,
    natDegree_mul one_sub_X_ne_zero_complex (evenDirichletPolynomial_ne_zero hC hχ heven),
    natDegree_one_sub_X_complex,Nat.add_comm]

/-- Even nonprincipal characters cannot have modulus degree zero or one. -/
theorem two_le_natDegree_of_even_nonprincipal_mulChar {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1) :
    2 ≤ C.natDegree := by
  have hdeg := natDegree_polynomialDirichletPolynomial_lt hC hχ
  rw [natDegree_polynomialDirichletPolynomial_eq_even_add_one hC hχ heven] at hdeg
  omega

/-- Removing the trivial factor improves the degree bound by one. -/
theorem natDegree_evenDirichletPolynomial_le {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1) :
    (evenDirichletPolynomial C χ).natDegree ≤ C.natDegree-2 := by
  have hdeg := natDegree_polynomialDirichletPolynomial_lt hC hχ
  rw [natDegree_polynomialDirichletPolynomial_eq_even_add_one hC hχ heven] at hdeg
  omega

/-- Every actual residual root is an actual root of the L-polynomial. -/
theorem roots_evenDirichletPolynomial_subset {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1)
    {z : ℂ} (hz : z ∈ (evenDirichletPolynomial C χ).roots) :
    z ∈ (polynomialDirichletPolynomial C χ).roots := by
  apply (mem_roots (polynomialDirichletPolynomial_ne_zero hC hχ)).mpr
  have hz' := (mem_roots (evenDirichletPolynomial_ne_zero hC hχ heven)).mp hz
  change (polynomialDirichletPolynomial C χ).eval z = 0
  rw [polynomialDirichletPolynomial_eq_one_sub_X_mul_even hC hχ heven,eval_mul,hz',mul_zero]

/-- The linear residual coefficient restores the removed trivial root. -/
theorem coeff_one_evenDirichletPolynomial {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1) :
    (evenDirichletPolynomial C χ).coeff 1 =
      1 + ∑' f : MonicDegree F 1, χ (AdjoinRoot.mk C f.val) := by
  have h := congrArg (fun p : ℂ[X] => p.coeff 1)
    (polynomialDirichletPolynomial_eq_one_sub_X_mul_even hC hχ heven)
  simp [mul_coeff_one,coeff_one,coeff_zero_evenDirichletPolynomial hC hχ heven] at h
  rw [coeff_polynomialDirichletPolynomial_of_nonprincipal hC hχ] at h
  linear_combination -h

/-- Inverse-root norm bounds are inherited by the residual even polynomial. -/
theorem inverse_root_bound_evenDirichletPolynomial {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1)
    {R : ℝ} (hR : ∀ z ∈ (polynomialDirichletPolynomial C χ).roots, ‖z⁻¹‖ ≤ R) :
    ∀ z ∈ (evenDirichletPolynomial C χ).roots, ‖z⁻¹‖ ≤ R := by
  intro z hz
  exact hR z (roots_evenDirichletPolynomial_subset hC hχ heven hz)

omit [Finite F] in
/-- The linear coefficient of normalized root factors is the negative sum of their parameters. -/
theorem coeff_one_prod_one_sub_C_mul_X {ι : Type*} (s : Finset ι) (α : ι → ℂ) :
    (∏ i ∈ s, (1-Polynomial.C (α i)*X)).coeff 1 = -∑ i ∈ s, α i := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,mul_coeff_one,ih]
    simp [coeff_zero_prod,coeff_one]

omit [Finite F] in
/-- A normalized complex polynomial's linear coefficient is bounded by its degree times the
supplied norm bound for inverses of its actual roots. -/
theorem norm_coeff_one_le_natDegree_mul_of_inverse_root_bound {p : ℂ[X]}
    (hp : p.coeff 0 = 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z ∈ p.roots, ‖z⁻¹‖ ≤ R) :
    ‖p.coeff 1‖ ≤ p.natDegree * R := by
  obtain ⟨r,hr,α,hp',hα⟩ := exists_complex_polynomial_prod_one_sub_of_root_bound hp hR
  have hcoeff : p.coeff 1 = -∑ i : Fin r, α i := by
    rw [hp',coeff_one_prod_one_sub_C_mul_X]
  calc
    ‖p.coeff 1‖ = ‖∑ i : Fin r, α i‖ := by rw [hcoeff,norm_neg]
    _ ≤ ∑ i : Fin r, ‖α i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin r, R := Finset.sum_le_sum (fun i _ => hα i)
    _ = (r : ℝ)*R := by simp
    _ ≤ p.natDegree * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hR0

/-- The even character linear sum has the sharper degree-minus-two root bound. -/
theorem norm_one_add_linear_sum_le_even_degree_mul {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z ∈ (polynomialDirichletPolynomial C χ).roots, ‖z⁻¹‖ ≤ R) :
    ‖1 + ∑' f : MonicDegree F 1, χ (AdjoinRoot.mk C f.val)‖ ≤ (C.natDegree-2 : ℕ)*R := by
  rw [←coeff_one_evenDirichletPolynomial hC hχ heven]
  exact (norm_coeff_one_le_natDegree_mul_of_inverse_root_bound
    (coeff_zero_evenDirichletPolynomial hC hχ heven) hR0
    (inverse_root_bound_evenDirichletPolynomial hC hχ heven hR)).trans
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast natDegree_evenDirichletPolynomial_le hC hχ heven) hR0)

/-- Degree four gives the sharp factor two, under the explicitly supplied root bound. -/
theorem norm_one_add_linear_sum_le_two_mul_of_degree_four {C : F[X]} (hC : C.Monic)
    (hdeg : C.natDegree = 4) {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ z ∈ (polynomialDirichletPolynomial C χ).roots, ‖z⁻¹‖ ≤ R) :
    ‖1 + ∑' f : MonicDegree F 1, χ (AdjoinRoot.mk C f.val)‖ ≤ 2*R := by
  simpa [hdeg] using norm_one_add_linear_sum_le_even_degree_mul hC hχ heven hR0 hR

/-- The degree-four square-root bound retains the actual L-root hypothesis. -/
theorem norm_one_add_linear_sum_le_two_sqrt_of_degree_four {C : F[X]} (hC : C.Monic)
    (hdeg : C.natDegree = 4) {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1)
    (hR : ∀ z ∈ (polynomialDirichletPolynomial C χ).roots,
      ‖z⁻¹‖ ≤ Real.sqrt (Nat.card F)) :
    ‖1 + ∑' f : MonicDegree F 1, χ (AdjoinRoot.mk C f.val)‖ ≤ 2*Real.sqrt (Nat.card F) :=
  norm_one_add_linear_sum_le_two_mul_of_degree_four hC hdeg hχ heven (Real.sqrt_nonneg _) hR

/-- The same degree-four estimate in real-power notation. -/
theorem norm_one_add_linear_sum_le_two_rpow_of_degree_four {C : F[X]} (hC : C.Monic)
    (hdeg : C.natDegree = 4) {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    (heven : ∀ a : F, a ≠ 0 → χ (AdjoinRoot.mk C (Polynomial.C a)) = 1)
    (hR : ∀ z ∈ (polynomialDirichletPolynomial C χ).roots,
      ‖z⁻¹‖ ≤ (Nat.card F : ℝ)^((1 : ℝ)/2)) :
    ‖1 + ∑' f : MonicDegree F 1, χ (AdjoinRoot.mk C f.val)‖ ≤
      2*(Nat.card F : ℝ)^((1 : ℝ)/2) :=
  norm_one_add_linear_sum_le_two_mul_of_degree_four hC hdeg hχ heven
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR

end
end ChowlaAndTwinPrimeOverFqT
