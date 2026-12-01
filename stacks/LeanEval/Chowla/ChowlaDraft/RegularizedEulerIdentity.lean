import Mathlib
import LeanEval.Chowla.ChowlaDraft.WeightedCoefficientSummability

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Euler product identity for regularized coefficients

Bijection `primeSupportEquivMonic` between finite prime supports with exponents and monic polynomials, used to rewrite sums over monic polynomials as Euler products.
-/

section

namespace ChowlaAndTwinPrimeOverFqT

open Filter UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical Topology

/-- A summable finite product over independent choices has the product of the coordinate sums. -/
theorem tsum_finite_independent_prod {ι κ : Type*} [Fintype ι]
    (a : ι → κ → ℝ) (ha : ∀ i, Summable (a i))
    (hprod : Summable (fun f : ι → κ ↦ ∏ i, a i (f i))) :
    (∑' f : ι → κ, ∏ i, a i (f i)) = ∏ i, ∑' k, a i k := by
  classical
  have hcofinal : Tendsto (fun s : Finset κ ↦ Fintype.piFinset (fun _ : ι ↦ s))
      atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro t
    refine ⟨t.biUnion (fun f ↦ Finset.univ.image f), ?_⟩
    intro s hs f hf
    apply Fintype.mem_piFinset.mpr
    intro i
    apply hs
    exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hleft := hprod.hasSum.comp hcofinal
  have hright : Tendsto (fun s : Finset κ ↦ ∏ i, ∑ k ∈ s, a i k)
      atTop (𝓝 (∏ i, ∑' k, a i k)) := by
    apply tendsto_finsetProd
    intro i hi
    exact (ha i).hasSum
  have heq : (fun s : Finset κ ↦ ∑ f ∈ Fintype.piFinset (fun _ : ι ↦ s), ∏ i, a i (f i)) =
      (fun s : Finset κ ↦ ∏ i, ∑ k ∈ s, a i k) := by
    funext s
    exact Finset.sum_prod_piFinset s a
  exact tendsto_nhds_unique (heq ▸ hleft) hright

variable {F : Type*} [Field F]

/-- Multiply one positive power of each prime in a finite support. -/
noncomputable def primeSupportProduct (s : Finset (primes F)) (e : s → ℕ+) :
    {f : F[X] // f.Monic} :=
  ⟨∏ P : s, P.val.val ^ (e P : ℕ), Polynomial.monic_prod_of_monic _ _
    (fun P _ ↦ P.val.property.1.pow (e P : ℕ))⟩

/-- The normalized factors of a finite product of nonzero polynomials are the sum of those of the factors. -/
private theorem normalizedFactors_finset_prod {ι : Type*} (s : Finset ι) (a : ι → F[X])
    (ha : ∀ i ∈ s, a i ≠ 0) :
    normalizedFactors (∏ i ∈ s, a i) = ∑ i ∈ s, normalizedFactors (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      normalizedFactors_mul (ha i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))]

/-- The prime multiplicity in a support product is the prescribed exponent. -/
theorem count_normalizedFactors_primeSupportProduct (s : Finset (primes F))
    (e : s → ℕ+) (P : primes F) :
    (normalizedFactors (primeSupportProduct s e).val).count P.val =
      if hp : P ∈ s then (e ⟨P, hp⟩ : ℕ) else 0 := by
  change (normalizedFactors (∏ Q : s, Q.val.val ^ (e Q : ℕ))).count P.val = _
  rw [normalizedFactors_finset_prod _ _ (fun Q _ ↦ pow_ne_zero _ Q.val.property.1.ne_zero),
    Multiset.count_sum']
  simp_rw [fun Q : s ↦ Q.val.property.2.normalizedFactors_pow (e Q : ℕ),
    fun Q : s ↦ Q.val.property.1.normalize_eq_self]
  by_cases hp : P ∈ s
  · rw [dite_eq_left hp, Finset.sum_eq_single (⟨P, hp⟩ : s)]
    · simp
    · intro Q hQ hne
      have hne' : Q.val.val ≠ P.val := fun heq ↦ hne (Subtype.ext (Subtype.ext heq))
      simp [Multiset.count_replicate, hne']
    · simp
  · rw [dite_eq_right hp]
    apply Finset.sum_eq_zero
    intro Q hQ
    have hne : Q.val.val ≠ P.val := by
      intro heq
      exact hp ((Subtype.ext heq : Q.val = P) ▸ Q.property)
    simp [Multiset.count_replicate, hne]

/-- The finite prime support and all its positive exponents are uniquely determined by the product. -/
theorem primeSupportProduct_injective : Function.Injective
    (fun a : (s : Finset (primes F)) × (s → ℕ+) ↦ primeSupportProduct a.1 a.2) := by
  rintro ⟨s,e⟩ ⟨t,d⟩ H
  have hcount (P : primes F) := congrArg
    (fun f : {f : F[X] // f.Monic} ↦ (normalizedFactors f.val).count P.val) H
  have hst : s = t := by
    apply Finset.Subset.antisymm
    · intro P hp
      by_contra hpt
      have hc := hcount P
      rw [count_normalizedFactors_primeSupportProduct, count_normalizedFactors_primeSupportProduct,
        dite_eq_left hp, dite_eq_right hpt] at hc
      exact (e ⟨P,hp⟩).ne_zero hc
    · intro P hp
      by_contra hps
      have hc := hcount P
      rw [count_normalizedFactors_primeSupportProduct, count_normalizedFactors_primeSupportProduct,
        dite_eq_right hps, dite_eq_left hp] at hc
      exact (d ⟨P,hp⟩).ne_zero hc.symm
  subst t
  have hed : e = d := by
    funext P
    apply PNat.coe_injective
    have hc := hcount P.val
    simpa only [count_normalizedFactors_primeSupportProduct, dite_eq_left P.property] using hc
  subst d
  rfl

/-- Every monic polynomial is a product with finite prime support and positive exponents. -/
theorem primeSupportProduct_surjective : Function.Surjective
    (fun a : (s : Finset (primes F)) × (s → ℕ+) ↦ primeSupportProduct a.1 a.2) := by
  intro f
  let s : Finset (primes F) := (monicPrimePowerLabels f).image Prod.fst
  have hcount (P : s) : 0 < (normalizedFactors f.val).count P.val.val := by
    obtain ⟨pe, hpe, heq⟩ := Finset.mem_image.mp P.property
    rw [← heq, (mem_monicPrimePowerLabels_iff f pe.1 pe.2).mp hpe]
    exact pe.2.property
  let e : s → ℕ+ := fun P ↦ ⟨(normalizedFactors f.val).count P.val.val, hcount P⟩
  refine ⟨⟨s,e⟩, Subtype.ext ?_⟩
  change (∏ P : s, P.val.val ^ (e P : ℕ)) = f.val
  rw [← prod_monicPrimePowerLabels f]
  symm
  apply Finset.prod_bij (fun pe hpe ↦ (⟨pe.1, Finset.mem_image_of_mem Prod.fst hpe⟩ : s))
  · intro pe hpe
    exact Finset.mem_univ _
  · intro a ha b hb hab
    apply injOn_fst_monicPrimePowerLabels f ha hb
    exact congrArg Subtype.val hab
  · intro P hP
    obtain ⟨pe,hpe,heq⟩ := Finset.mem_image.mp P.property
    exact ⟨pe,hpe,Subtype.ext heq⟩
  · intro pe hpe
    change pe.1.val ^ (pe.2 : ℕ) = pe.1.val ^ (normalizedFactors f.val).count pe.1.val
    rw [(mem_monicPrimePowerLabels_iff f pe.1 pe.2).mp hpe]

/-- Finite prime supports and positive exponents give a canonical enumeration of monic polynomials. -/
noncomputable def primeSupportEquivMonic :
    ((s : Finset (primes F)) × (s → ℕ+)) ≃ {f : F[X] // f.Monic} :=
  Equiv.ofBijective _ ⟨primeSupportProduct_injective, primeSupportProduct_surjective⟩

/-- The labels of a support product are precisely its prescribed support-exponent pairs. -/
theorem monicPrimePowerLabels_primeSupportProduct (s : Finset (primes F)) (e : s → ℕ+) :
    monicPrimePowerLabels (primeSupportProduct s e) =
      Finset.univ.image (fun P : s ↦ (P.val, e P)) := by
  ext pe
  rw [mem_monicPrimePowerLabels_iff, count_normalizedFactors_primeSupportProduct]
  by_cases hp : pe.1 ∈ s
  · rw [dite_eq_left hp]
    constructor
    · intro heq
      apply Finset.mem_image.mpr
      refine ⟨⟨pe.1,hp⟩, Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · rfl
      · exact PNat.coe_injective heq
    · intro hm
      obtain ⟨P,hP,heq⟩ := Finset.mem_image.mp hm
      have hfst := congrArg Prod.fst heq
      have hPval : P = ⟨pe.1,hp⟩ := Subtype.ext hfst
      subst P
      exact congrArg (fun x : primes F × ℕ+ ↦ (x.2 : ℕ)) heq
  · rw [dite_eq_right hp]
    constructor
    · intro heq
      exact (pe.2.ne_zero heq.symm).elim
    · intro hm
      obtain ⟨P,hP,heq⟩ := Finset.mem_image.mp hm
      exact (hp ((congrArg Prod.fst heq) ▸ P.property)).elim

variable [Finite F]

/-- The coefficient of a support product is the product of its positive-prime-power coefficients. -/
theorem weighted_regularized_primeSupportProduct (s : Finset (primes F))
    (e : s → ℕ+) (h : F[X]) (z : ℝ) :
    regularizedPolynomialWeight (coprimeMobiusTotientWeight h) (primeSupportProduct s e).val *
      z ^ (primeSupportProduct s e).val.natDegree =
        ∏ P : s, primePowerEulerWeight h z (P.val,e P) := by
  rw [weighted_regularizedPolynomialWeight_eq_prod, monicPrimePowerLabels_primeSupportProduct,
    Finset.prod_image]
  intro a ha b hb hab
  exact Subtype.ext (congrArg Prod.fst hab)

/-- The signed positive-prime-power series sums to the regularized local deviation. -/
theorem hasSum_primePowerEulerWeight (P : primes F) (h : F[X])
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    HasSum (fun e : ℕ+ ↦ primePowerEulerWeight h z (P,e))
      (regularizedEulerFactor P h z - 1) := by
  let r := z ^ (P : F[X]).natDegree / ‖P‖
  have hr : 0 ≤ r := div_nonneg (pow_nonneg hz _) (zero_lt_one.trans (one_lt_norm_prime P)).le
  have hd := regularizedEulerFactor_denominator_lower P hz hzq
  have hr1 : r < 1 := by
    have := hd.1.trans_le hd.2
    change 0 < 1 - r at this
    linarith
  rw [regularizedEulerFactor_sub_one_eq_primeSign P h hz hzq]
  simpa only [primePowerEulerWeight, r, mul_div_assoc] using
    (hasSum_pnat_geometric hr hr1).mul_left (regularizedPrimeSign h P)

/-- Finite-support exponent summation is the product of its local deviations. -/
theorem tsum_weighted_regularized_primeSupportProduct (s : Finset (primes F))
    {h : F[X]} (hh : h ≠ 0) {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    (∑' e : s → ℕ+,
      regularizedPolynomialWeight (coprimeMobiusTotientWeight h) (primeSupportProduct s e).val *
        z ^ (primeSupportProduct s e).val.natDegree) =
          ∏ P ∈ s, (regularizedEulerFactor P h z - 1) := by
  have hsig := (summable_weighted_regularizedPolynomialWeight hh hz hzq).comp_injective
    (primeSupportProduct_injective (F := F))
  have hs := hsig.sigma_factor s
  simp only [Function.comp_def, weighted_regularized_primeSupportProduct] at hs ⊢
  rw [tsum_finite_independent_prod
    (fun P : s ↦ fun e : ℕ+ ↦ primePowerEulerWeight h z (P.val,e))
    (fun P ↦ (hasSum_primePowerEulerWeight P.val h hz hzq).summable) hs]
  simp_rw [(fun P : primes F ↦ (hasSum_primePowerEulerWeight P h hz hzq).tsum_eq)]
  exact Finset.prod_coe_sort s (fun P : primes F ↦ regularizedEulerFactor P h z - 1)

/-- The exact weighted coefficient sum is the product of the regularized local factors. -/
theorem hasProd_regularizedEulerFactor_weighted {h : F[X]} (hh : h ≠ 0)
    {z : ℝ} (hz : 0 ≤ z) (hzq : z < Nat.card F) :
    HasProd (fun P : primes F ↦ regularizedEulerFactor P h z)
      (∑' f : {f : F[X] // f.Monic},
        regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f.val * z ^ f.val.natDegree) := by
  have hsum := (summable_weighted_regularizedPolynomialWeight hh hz hzq).hasSum
  have hsig := (primeSupportEquivMonic (F := F)).hasSum_iff.mpr hsum
  have hsummable := (summable_weighted_regularizedPolynomialWeight hh hz hzq).comp_injective
    (primeSupportProduct_injective (F := F))
  have hlocal (s : Finset (primes F)) :
      HasSum (fun e : s → ℕ+ ↦
        regularizedPolynomialWeight (coprimeMobiusTotientWeight h) (primeSupportProduct s e).val *
          z ^ (primeSupportProduct s e).val.natDegree)
        (∏ P ∈ s, (regularizedEulerFactor P h z - 1)) := by
    rw [← tsum_weighted_regularized_primeSupportProduct s hh hz hzq]
    exact (hsummable.sigma_factor s).hasSum
  have hfinite := hsig.sigma hlocal
  have hp := hasProd_one_add_of_hasSum_prod hfinite
  convert hp using 1
  all_goals try rfl
  funext P
  ring

/-- The sum of regularized polynomial coefficients is exactly the frozen singular series. -/
theorem tsum_regularizedPolynomialWeight_eq_singularSeries {h : F[X]} (hh : h ≠ 0) :
    (∑' f : {f : F[X] // f.Monic},
      regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f.val) = 𝔖_q h := by
  have hq : (1 : ℝ) < Nat.card F := by
    let := Fintype.ofFinite F
    exact_mod_cast (show 1 < Nat.card F by
      simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  calc
    _ = ∏' P : primes F, regularizedEulerFactor P h 1 := by
      simpa only [one_pow, mul_one] using
        (hasProd_regularizedEulerFactor_weighted hh (show (0 : ℝ) ≤ 1 by norm_num) hq).tprod_eq.symm
    _ = 𝔖_q h := tprod_regularizedEulerFactor_one h

/-- Grouping by degree identifies the regularized coefficient sum with the frozen singular series. -/
theorem tsum_regularizedMobiusTotientCoefficient_eq_singularSeries {h : F[X]} (hh : h ≠ 0) :
    (∑' n : ℕ, regularizedMobiusTotientCoefficient h n) = 𝔖_q h := by
  have hq : (1 : ℝ) < Nat.card F := by
    let := Fintype.ofFinite F
    exact_mod_cast (show 1 < Nat.card F by
      simpa only [Nat.card_eq_fintype_card] using Fintype.one_lt_card (α := F))
  have hsum : Summable (fun f : {f : F[X] // f.Monic} ↦
      regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f.val) := by
    simpa only [one_pow, mul_one] using
      summable_weighted_regularizedPolynomialWeight hh (show (0 : ℝ) ≤ 1 by norm_num) hq
  let E : (Σ n : ℕ, MonicDegree F n) ≃ {f : F[X] // f.Monic} :=
    Equiv.ofBijective (fun s ↦ ⟨s.2.val,s.2.property.1⟩)
      ⟨monicDegree_sigma_forget_injective,
        fun f ↦ ⟨⟨f.val.natDegree,⟨f.val,f.property,rfl⟩⟩,rfl⟩⟩
  have hs := hsum.comp_injective E.injective
  calc
    _ = ∑' s : (Σ n : ℕ, MonicDegree F n),
        regularizedPolynomialWeight (coprimeMobiusTotientWeight h) s.2.val :=
      hs.tsum_sigma.symm
    _ = ∑' f : {f : F[X] // f.Monic},
        regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f.val :=
      E.tsum_eq (fun f : {f : F[X] // f.Monic} ↦
        regularizedPolynomialWeight (coprimeMobiusTotientWeight h) f.val)
    _ = 𝔖_q h := tsum_regularizedPolynomialWeight_eq_singularSeries hh

end ChowlaAndTwinPrimeOverFqT
