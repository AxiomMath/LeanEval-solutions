module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.PolynomialAdditiveConductor

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Conductor bound for Kloosterman sums over polynomial rings

Degenerate cases of complete and mixed Kloosterman sums over a finite field, and the resulting conductor-type bounds for products and polynomial moduli, assuming the finite-field Weil bound `FiniteFieldKloostermanWeil`.
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open scoped BigOperators Classical
noncomputable section

/-- The only analytic hypothesis used below: the classical nondegenerate local
Kloosterman bound. Degenerate coefficients are deliberately excluded. -/
def FiniteFieldKloostermanWeilBound (K : Type*) [Field K] [Fintype K] : Prop :=
  ∀ ψ : AddChar K ℂ, ψ≠0 → ∀ a b : K, a≠0 → b≠0 →
    ‖completeKloostermanSum ψ a b‖≤2*Real.sqrt (Nat.card K : ℝ)

section Field
variable {K : Type*} [Field K] [Fintype K]

/-- Both mixed coefficients vanish precisely when every unit contributes one. -/
theorem mixedKloostermanSum_degenerate (ψ : AddChar K ℂ) {c g h : K}
    (hcg : c*g=0) (hh : h=0) :
    mixedKloostermanSum (ψ.mulShift c) ψ g h = (Fintype.card K-1 : ℕ) := by
  rw [mixedKloostermanSum_mulShift_left,hcg,hh,completeKloostermanSum_zero_zero]

/-- With only the mixed reciprocal coefficient zero, orthogonality gives minus one. -/
theorem mixedKloostermanSum_zero_reciprocal {ψ : AddChar K ℂ} (hψ : ψ≠0)
    {c g h : K} (hcg : c*g=0) (hh : h≠0) :
    mixedKloostermanSum (ψ.mulShift c) ψ g h = -1 := by
  rw [mixedKloostermanSum_mulShift_left,hcg]
  exact completeKloostermanSum_zero_left ψ hψ hh

/-- With only the mixed linear coefficient zero, orthogonality gives minus one. -/
theorem mixedKloostermanSum_zero_linear {ψ : AddChar K ℂ} (hψ : ψ≠0)
    {c g h : K} (hcg : c*g≠0) (hh : h=0) :
    mixedKloostermanSum (ψ.mulShift c) ψ g h = -1 := by
  rw [mixedKloostermanSum_mulShift_left,hh]
  exact completeKloostermanSum_zero_right ψ hψ hcg

/-- If both phases use a zero scalar shift, the sum is the full unit count,
regardless of the two coefficients. -/
theorem completeKloostermanSum_zero_scalar (ψ : AddChar K ℂ) (g h : K) :
    completeKloostermanSum (ψ.mulShift 0) g h = (Fintype.card K-1 : ℕ) := by
  rw [completeKloostermanSum_mulShift]
  simp only [zero_mul,completeKloostermanSum_zero_zero]

/-- The local Weil estimate plus exact degeneracies gives a bound valid for all coefficients. -/
theorem norm_completeKloostermanSum_le_degenerate_factor
    (hWeil : FiniteFieldKloostermanWeilBound K) {ψ : AddChar K ℂ} (hψ : ψ≠0) (a b : K) :
    ‖completeKloostermanSum ψ a b‖ ≤
      2*Real.sqrt (Nat.card K : ℝ)*(if a=0 ∧ b=0 then Real.sqrt (Nat.card K : ℝ) else 1) := by
  have hQ : (1 : ℝ)≤ Nat.card K := by exact_mod_cast (Nat.card_pos (α := K))
  have hs : 1≤ Real.sqrt (Nat.card K : ℝ) := Real.one_le_sqrt.mpr hQ
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      rw [completeKloostermanSum_zero_zero]
      simp only [and_self,ite_true,Complex.norm_natCast]
      have hle : ((Fintype.card K-1 : ℕ) : ℝ)≤(Nat.card K : ℝ) := by
        rw [Nat.card_eq_fintype_card]
        exact_mod_cast Nat.sub_le (Fintype.card K) 1
      have he := Real.sq_sqrt (show (0 : ℝ)≤ Nat.card K by positivity)
      nlinarith
    · rw [completeKloostermanSum_zero_left ψ hψ hb]
      simp only [hb,and_false,ite_false,mul_one,norm_neg,norm_one]
      linarith
  · by_cases hb : b=0
    · subst b
      rw [completeKloostermanSum_zero_right ψ hψ ha]
      simp only [ha,false_and,ite_false,mul_one,norm_neg,norm_one]
      linarith
    · simpa only [ha,false_and,ite_false,mul_one] using hWeil ψ hψ a b ha hb

/-- In the mixed convention only the reciprocal coefficient is multiplied by the scalar. -/
theorem norm_mixedKloostermanSum_le_degenerate_factor
    (hWeil : FiniteFieldKloostermanWeilBound K) {ψ : AddChar K ℂ} (hψ : ψ≠0)
    (c g h : K) :
    ‖mixedKloostermanSum (ψ.mulShift c) ψ g h‖ ≤
      2*Real.sqrt (Nat.card K : ℝ)*
        (if c*g=0 ∧ h=0 then Real.sqrt (Nat.card K : ℝ) else 1) := by
  rw [mixedKloostermanSum_mulShift_left]
  exact norm_completeKloostermanSum_le_degenerate_factor hWeil hψ _ _

/-- In the both-phases convention a zero scalar makes every coefficient degenerate. -/
theorem norm_shiftedKloostermanSum_le_degenerate_factor
    (hWeil : FiniteFieldKloostermanWeilBound K) {ψ : AddChar K ℂ} (hψ : ψ≠0)
    (c g h : K) :
    ‖completeKloostermanSum (ψ.mulShift c) g h‖ ≤
      2*Real.sqrt (Nat.card K : ℝ)*
        (if c=0 ∨ (g=0 ∧ h=0) then Real.sqrt (Nat.card K : ℝ) else 1) := by
  rw [completeKloostermanSum_mulShift]
  simpa only [mul_eq_zero,← or_and_left] using
    norm_completeKloostermanSum_le_degenerate_factor hWeil hψ (c*g) (c*h)
end Field

section Product
variable {ι : Type*} [Fintype ι]

/-- The product of local degeneracy factors is the square root of the selected cardinal product. -/
theorem prod_sqrt_degenerate_factor (Q : ι → ℝ) (hQ : ∀ i, 0≤ Q i) (D : ι → Prop) [DecidablePred D] :
    (∏ i, 2*Real.sqrt (Q i)*(if D i then Real.sqrt (Q i) else 1)) =
      2^(Fintype.card ι)*Real.sqrt (∏ i, Q i)*Real.sqrt (∏ i with D i, Q i) := by
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ]
  rw [Real.sqrt_prod Finset.univ (fun i _ => hQ i),
    Real.sqrt_prod (Finset.univ.filter D) (fun i _ => hQ i),Finset.prod_filter]

variable {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)]

/-- Complete sums on a product of fields retain every local degeneracy factor. -/
theorem norm_completeKloostermanSum_pi_le_conductor
    (hWeil : ∀ i, FiniteFieldKloostermanWeilBound (K i))
    {ψ : AddChar (∀ i, K i) ℂ} (hψ : ψ.IsPrimitive) (a b : ∀ i, K i) :
    ‖completeKloostermanSum ψ a b‖ ≤
      2^(Fintype.card ι)*Real.sqrt (∏ i, (Nat.card (K i) : ℝ))*
        Real.sqrt (∏ i with a i=0 ∧ b i=0, (Nat.card (K i) : ℝ)) := by
  have hlocal := (fieldProduct_addChar_isPrimitive_iff ψ).mp hψ
  calc
    _ ≤ ∏ i, 2*Real.sqrt (Nat.card (K i) : ℝ)*
        (if a i=0 ∧ b i=0 then Real.sqrt (Nat.card (K i) : ℝ) else 1) :=
      norm_completeKloostermanSum_pi_le ψ a b _
        (fun i => norm_completeKloostermanSum_le_degenerate_factor (hWeil i) (hlocal i) _ _)
    _ = _ := prod_sqrt_degenerate_factor (fun i => (Nat.card (K i) : ℝ))
      (fun i => Nat.cast_nonneg _) (fun i => a i=0 ∧ b i=0)

/-- Mixed phases have the local correction cg=0 and h=0. -/
theorem norm_mixedKloostermanSum_pi_le_conductor
    (hWeil : ∀ i, FiniteFieldKloostermanWeilBound (K i))
    {ψ : AddChar (∀ i, K i) ℂ} (hψ : ψ.IsPrimitive) (c g h : ∀ i, K i) :
    ‖mixedKloostermanSum (ψ.mulShift c) ψ g h‖ ≤
      2^(Fintype.card ι)*Real.sqrt (∏ i, (Nat.card (K i) : ℝ))*
        Real.sqrt (∏ i with c i*g i=0 ∧ h i=0, (Nat.card (K i) : ℝ)) := by
  rw [mixedKloostermanSum_mulShift_left]
  exact norm_completeKloostermanSum_pi_le_conductor hWeil hψ _ _

/-- When both phases are inside the shifted character, inactive coordinates
must be retained even if one coefficient does not vanish. -/
theorem norm_shiftedKloostermanSum_pi_le_conductor
    (hWeil : ∀ i, FiniteFieldKloostermanWeilBound (K i))
    {ψ : AddChar (∀ i, K i) ℂ} (hψ : ψ.IsPrimitive) (c g h : ∀ i, K i) :
    ‖completeKloostermanSum (ψ.mulShift c) g h‖ ≤
      2^(Fintype.card ι)*Real.sqrt (∏ i, (Nat.card (K i) : ℝ))*
        Real.sqrt (∏ i with c i=0 ∨ (g i=0 ∧ h i=0), (Nat.card (K i) : ℝ)) := by
  rw [completeKloostermanSum_mulShift]
  simpa only [Pi.mul_apply,mul_eq_zero,← or_and_left] using
    norm_completeKloostermanSum_pi_le_conductor hWeil hψ (c*g) (c*h)
end Product

/-- Any finite field-product CRT transports the conductor-aware estimate exactly. -/
theorem norm_completeKloostermanSum_ringEquiv_le_conductor
    {R : Type*} [CommRing R] [Fintype R] {ι : Type*} [Fintype ι]
    {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    (e : R ≃+* (∀ i, K i)) (hWeil : ∀ i, FiniteFieldKloostermanWeilBound (K i))
    {ψ : AddChar R ℂ} (hψ : ψ.IsPrimitive) (a b : R) :
    ‖completeKloostermanSum ψ a b‖ ≤
      2^(Fintype.card ι)*Real.sqrt (∏ i, (Nat.card (K i) : ℝ))*
        Real.sqrt (∏ i with e a i=0 ∧ e b i=0, (Nat.card (K i) : ℝ)) := by
  rw [completeKloostermanSum_ringEquiv e]
  exact norm_completeKloostermanSum_pi_le_conductor hWeil
    ((addChar_ringEquiv_isPrimitive_iff e.symm ψ).mpr hψ) _ _

section Polynomial
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial ChowlaAndTwinPrimeOverFqT
variable {F : Type*} [Field F]

/-- For a squarefree modulus, its gcd with r is the product of precisely the local
factors at which r vanishes. -/
theorem squarefree_gcd_eq_primeFactor_prod {M : F[X]} (hM : M.Monic)
    (hsM : Squarefree M) (r : F[X]) :
    gcd M r = ∏ P ∈ (Finset.univ : Finset (polynomialPrimeFactor M)).filter
      (fun P : polynomialPrimeFactor M => (P : F[X])∣r), (P : F[X]) := by
  have hD : (gcd M r).Monic := monic_gcd_of_left_ne_zero hM.ne_zero
  have hflat : gcd M r = ∏ P ∈ (normalizedFactors M).toFinset.filter (fun P => P∣r), P := by
    rw [← squarefree_monic_prod_factorSet hD (hsM.gcd_left r)]
    apply Finset.prod_congr
    · ext P
      simp only [Multiset.mem_toFinset,Finset.mem_filter,
        Polynomial.mem_normalizedFactors_iff hD.ne_zero,
        Polynomial.mem_normalizedFactors_iff hM.ne_zero,dvd_gcd_iff]
      tauto
    · intro P _
      rfl
  rw [hflat,Finset.prod_filter,Finset.prod_filter]
  exact (Finset.prod_attach (normalizedFactors M).toFinset
    (fun P => if P∣r then P else 1)).symm

/-- The mixed exceptional factors have the total degree of the simultaneous gcd. -/
theorem sum_primeFactor_degrees_common_zeros {M : F[X]} (hM : M.Monic)
    (hsM : Squarefree M) (a b : F[X]) :
    (∑ P ∈ (Finset.univ : Finset (polynomialPrimeFactor M)).filter
      (fun P : polynomialPrimeFactor M => (P : F[X])∣a ∧ (P : F[X])∣b), (P : F[X]).natDegree) = (gcd M (gcd a b)).natDegree := by
  rw [squarefree_gcd_eq_primeFactor_prod hM hsM (gcd a b)]
  simp only [dvd_gcd_iff]
  symm
  exact natDegree_prod_of_monic _ _ (fun P _ => polynomialPrimeFactor_monic hM.ne_zero P)

/-- The total degree is the sum of the degrees of the distinct CRT fields. -/
theorem sum_polynomialPrimeFactor_degrees {M : F[X]} (hM : M.Monic) (hsM : Squarefree M) :
    (∑ P : polynomialPrimeFactor M, (P : F[X]).natDegree) = M.natDegree := by
  calc
    _ = (∏ P : polynomialPrimeFactor M, (P : F[X])).natDegree :=
      (natDegree_prod_of_monic Finset.univ (fun P : polynomialPrimeFactor M => (P : F[X]))
        (fun P _ => polynomialPrimeFactor_monic hM.ne_zero P)).symm
    _ = _ := congrArg natDegree (polynomialPrimeFactor_prod hM hsM)

/-- Residue cardinality is the base-field cardinality to the polynomial degree. -/
theorem natCard_polynomialQuotient_eq_pow {M : F[X]} (hM : M≠0) :
    Nat.card (AdjoinRoot M) = Nat.card F^M.natDegree := by
  let : FiniteDimensional F (AdjoinRoot M) := (AdjoinRoot.powerBasis hM).finite
  rw [Module.natCard_eq_pow_finrank (K := F)]
  change Nat.card F^Module.finrank F (F[X] ⧸ Ideal.span {M}) = _
  rw [finrank_quotient_span_eq_natDegree]

/-- Products of local residue cardinalities package into the corresponding degree sum. -/
theorem prod_polynomialPrimeFactor_card {M : F[X]} (s : Finset (polynomialPrimeFactor M)) :
    (∏ P ∈ s, (Nat.card (AdjoinRoot (P : F[X])) : ℝ)) =
      (Nat.card F : ℝ)^(∑ P ∈ s, (P : F[X]).natDegree) := by
  simp_rw [natCard_polynomialQuotient_eq_pow (polynomialPrimeFactor_irreducible M _).ne_zero,Nat.cast_pow]
  exact Finset.prod_pow_eq_pow_sum s (fun P => (P : F[X]).natDegree) (Nat.card F : ℝ)

omit [Field F] in
/-- The square root of a polynomial norm has half the degree exponent. -/
theorem sqrt_natCard_pow_degree (n : ℕ) :
    Real.sqrt ((Nat.card F : ℝ)^n) = (Nat.card F : ℝ)^((n : ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

variable [Finite F] {M : F[X]}
local instance kloostermanPrimeFact (P : polynomialPrimeFactor M) :
    Fact (Irreducible (P : F[X])) := ⟨polynomialPrimeFactor_irreducible M P⟩
local instance kloostermanPrimeFinite (P : polynomialPrimeFactor M) :
    Finite (AdjoinRoot (P : F[X])) :=
  finite_quotient_span_polynomial (polynomialPrimeFactor_irreducible M P).ne_zero
local instance kloostermanPrimeFintype (P : polynomialPrimeFactor M) :
    Fintype (AdjoinRoot (P : F[X])) := Fintype.ofFinite _

/-- Squarefree polynomial CRT turns the local Weil hypotheses into the exact
simultaneous-gcd correction for arbitrary complete coefficients. -/
theorem norm_polynomial_completeKloostermanSum_le [Fintype (AdjoinRoot M)]
    (hM : M.Monic) (hsM : Squarefree M)
    (hWeil : ∀ P : polynomialPrimeFactor M, FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X])))
    {ψ : AddChar (AdjoinRoot M) ℂ} (hψ : ψ.IsPrimitive) (a b : F[X]) :
    ‖completeKloostermanSum ψ (AdjoinRoot.mk M a) (AdjoinRoot.mk M b)‖ ≤
      2^(Fintype.card (polynomialPrimeFactor M))*(Nat.card F : ℝ)^((M.natDegree : ℝ)/2)*
        (Nat.card F : ℝ)^(((gcd M (gcd a b)).natDegree : ℝ)/2) := by
  let e : AdjoinRoot M ≃+* (∀ P : polynomialPrimeFactor M, AdjoinRoot (P : F[X])) :=
    squarefreePolynomialCRT hM hsM
  have emk (f : F[X]) : e (AdjoinRoot.mk M f) =
      fun P : polynomialPrimeFactor M => AdjoinRoot.mk (P : F[X]) f :=
    squarefreePolynomialCRT_mk hM hsM f
  have ezero (P : polynomialPrimeFactor M) (f : F[X]) :
      AdjoinRoot.mk (P : F[X]) f=0 ↔ (P : F[X])∣f := Ideal.Quotient.eq_zero_iff_dvd _ _
  have hb := norm_completeKloostermanSum_ringEquiv_le_conductor
    e hWeil hψ (AdjoinRoot.mk M a) (AdjoinRoot.mk M b)
  have htotal : (∏ P : polynomialPrimeFactor M, (Nat.card (AdjoinRoot (P : F[X])) : ℝ)) =
      (Nat.card F : ℝ)^M.natDegree := by
    rw [prod_polynomialPrimeFactor_card,sum_polynomialPrimeFactor_degrees hM hsM]
  have hcommon : (∏ P : polynomialPrimeFactor M with
      e (AdjoinRoot.mk M a) P=0 ∧
      e (AdjoinRoot.mk M b) P=0,
      (Nat.card (AdjoinRoot (P : F[X])) : ℝ)) =
      (Nat.card F : ℝ)^(gcd M (gcd a b)).natDegree := by
    simp only [emk,ezero]
    rw [prod_polynomialPrimeFactor_card,sum_primeFactor_degrees_common_zeros hM hsM]
  rw [htotal,hcommon,sqrt_natCard_pow_degree,sqrt_natCard_pow_degree] at hb
  exact hb

/-- In the mixed convention the conductor loss is gcd(M,gcd(cg,h)), not the
conductor of c alone. -/
theorem norm_polynomial_mixedKloostermanSum_le [Fintype (AdjoinRoot M)]
    (hM : M.Monic) (hsM : Squarefree M)
    (hWeil : ∀ P : polynomialPrimeFactor M, FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X])))
    {ψ : AddChar (AdjoinRoot M) ℂ} (hψ : ψ.IsPrimitive) (c g h : F[X]) :
    ‖mixedKloostermanSum (ψ.mulShift (AdjoinRoot.mk M c)) ψ
      (AdjoinRoot.mk M g) (AdjoinRoot.mk M h)‖ ≤
      2^(Fintype.card (polynomialPrimeFactor M))*(Nat.card F : ℝ)^((M.natDegree : ℝ)/2)*
        (Nat.card F : ℝ)^(((gcd M (gcd (c*g) h)).natDegree : ℝ)/2) := by
  rw [mixedKloostermanSum_mulShift_left,← map_mul]
  exact norm_polynomial_completeKloostermanSum_le hM hsM hWeil hψ (c*g) h

/-- If both phases use the shifted character the correction instead contains
both scaled coefficients, including every prime dividing c. -/
theorem norm_polynomial_shiftedKloostermanSum_le [Fintype (AdjoinRoot M)]
    (hM : M.Monic) (hsM : Squarefree M)
    (hWeil : ∀ P : polynomialPrimeFactor M, FiniteFieldKloostermanWeilBound (AdjoinRoot (P : F[X])))
    {ψ : AddChar (AdjoinRoot M) ℂ} (hψ : ψ.IsPrimitive) (c g h : F[X]) :
    ‖completeKloostermanSum (ψ.mulShift (AdjoinRoot.mk M c))
      (AdjoinRoot.mk M g) (AdjoinRoot.mk M h)‖ ≤
      2^(Fintype.card (polynomialPrimeFactor M))*(Nat.card F : ℝ)^((M.natDegree : ℝ)/2)*
        (Nat.card F : ℝ)^(((gcd M (gcd (c*g) (c*h))).natDegree : ℝ)/2) := by
  rw [completeKloostermanSum_mulShift,← map_mul,← map_mul]
  exact norm_polynomial_completeKloostermanSum_le hM hsM hWeil hψ (c*g) (c*h)
end Polynomial

end
end ChowlaAndTwinPrimeOverFqT
