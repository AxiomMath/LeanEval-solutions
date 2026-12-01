import Mathlib
import LeanEval.Chowla.ChowlaDraft.PolynomialDirichletPolynomial
import LeanEval.Chowla.ChowlaDraft.PowerSeriesLogDerivative

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

section

/-! Polynomial von Mangoldt character sums are the negative power sums of actual inverse L-roots. -/
namespace ChowlaAndTwinPrimeOverFqT
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical
noncomputable section
variable {F : Type*} [Field F]

/-- Formal von Mangoldt character series, indexed by monic polynomial degree. -/
def polynomialVonMangoldtDirichletSeries (C : F[X]) (χ : MulChar (AdjoinRoot C) ℂ) :
    PowerSeries ℂ :=
  PowerSeries.mk (fun n => ∑' f : MonicDegree F n,
    (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val))

@[simp] theorem coeff_polynomialVonMangoldtDirichletSeries (C : F[X])
    (χ : MulChar (AdjoinRoot C) ℂ) (n : ℕ) :
    PowerSeries.coeff n (polynomialVonMangoldtDirichletSeries C χ) =
      ∑' f : MonicDegree F n, (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val) :=
  PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_polynomialVonMangoldtDirichletSeries (C : F[X])
    (χ : MulChar (AdjoinRoot C) ℂ) :
    PowerSeries.constantCoeff (polynomialVonMangoldtDirichletSeries C χ) = 0 := by
  rw [polynomialVonMangoldtDirichletSeries,PowerSeries.constantCoeff_mk,
    tsum_monicDegree_zero_complex (fun f => (vonMangoldt f : ℂ)*χ (AdjoinRoot.mk C f))]
  simp

/-- The exact von Mangoldt divisor convolution after casting to complex coefficients. -/
theorem vonMangoldt_eq_tsum_moebius_mul_natDegree_div_complex {f : F[X]} (hf : f.Monic) :
    (vonMangoldt f : ℂ) =
      ∑' a : monicDivisors f, (moebius a.val : ℂ)*((f/a.val).natDegree : ℂ) := by
  let := finite_monicDivisors_of_ne_zero hf.ne_zero
  let := Fintype.ofFinite (monicDivisors f)
  have h := vonMangoldt_eq_tsum_moebius_mul_natDegree_div hf
  simp only [tsum_fintype] at h ⊢
  exact_mod_cast h

variable [Finite F]

/-- Exact coefficient convolution of the Möbius series with the degree-weighted character series. -/
theorem polynomialVonMangoldtDirichletSeries_convolution (C : F[X])
    (χ : MulChar (AdjoinRoot C) ℂ) (n : ℕ) :
    (∑' f : MonicDegree F n, (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val)) =
      ∑ k ∈ Finset.range (n+1), PowerSeries.coeff k (polynomialMobiusDirichletSeries C χ)*
        ((n-k : ℕ) : ℂ)*PowerSeries.coeff (n-k) (polynomialDirichletSeries C χ) := by
  let : ∀ j : ℕ, Fintype (MonicDegree F j) := fun _ => Fintype.ofFinite _
  calc
    _ = ∑' f : MonicDegree F n, ∑' a : monicDivisors f.val,
        (moebius a.val : ℂ)*((f.val/a.val).natDegree : ℂ)*χ (AdjoinRoot.mk C f.val) := by
      apply tsum_congr
      intro f
      rw [vonMangoldt_eq_tsum_moebius_mul_natDegree_div_complex f.property.1,tsum_mul_right]
    _ = ∑ k ∈ Finset.range (n+1), ∑' x : MonicDegree F k, ∑' y : MonicDegree F (n-k),
        (moebius x.val : ℂ)*(((x.val*y.val)/x.val).natDegree : ℂ)*
          χ (AdjoinRoot.mk C (x.val*y.val)) :=
      tsum_monicDegree_divisors_phase n
        (fun f a => (moebius a : ℂ)*((f/a).natDegree : ℂ)*χ (AdjoinRoot.mk C f))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have hdiv (x : MonicDegree F k) (y : MonicDegree F (n-k)) : (x.val*y.val)/x.val=y.val :=
        (EuclideanDomain.div_eq_iff_eq_mul_of_dvd _ _ _ x.property.1.ne_zero
          (dvd_mul_right x.val y.val)).mpr rfl
      simp only [coeff_polynomialMobiusDirichletSeries,coeff_polynomialDirichletSeries,
        hdiv,tsum_fintype,Finset.sum_mul,Finset.mul_sum,map_mul]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [y.property.2]
      ring

/-- The von Mangoldt series is the exact formal logarithmic derivative of the Dirichlet series. -/
theorem polynomialVonMangoldtDirichletSeries_eq_X_derivative_mul_mobius (C : F[X])
    (χ : MulChar (AdjoinRoot C) ℂ) :
    polynomialVonMangoldtDirichletSeries C χ =
      PowerSeries.X*(PowerSeries.derivative (R := ℂ)) (polynomialDirichletSeries C χ)*
        polynomialMobiusDirichletSeries C χ := by
  rw [mul_comm (PowerSeries.X*(PowerSeries.derivative (R := ℂ)) (polynomialDirichletSeries C χ))]
  apply PowerSeries.ext
  intro n
  rw [coeff_polynomialVonMangoldtDirichletSeries,polynomialVonMangoldtDirichletSeries_convolution,
    PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => PowerSeries.coeff k (polynomialMobiusDirichletSeries C χ)*
        PowerSeries.coeff l (PowerSeries.X*(PowerSeries.derivative (R := ℂ)) (polynomialDirichletSeries C χ))) n]
  apply Finset.sum_congr rfl
  intro k _
  rw [powerSeries_coeff_X_derivative,mul_assoc]

/-- The same exact logarithmic derivative expressed using formal series inversion. -/
theorem polynomialVonMangoldtDirichletSeries_eq_X_logDerivative (C : F[X])
    (χ : MulChar (AdjoinRoot C) ℂ) :
    polynomialVonMangoldtDirichletSeries C χ =
      PowerSeries.X*(PowerSeries.derivative (R := ℂ)) (polynomialDirichletSeries C χ)*
        (polynomialDirichletSeries C χ)⁻¹ := by
  rw [polynomialVonMangoldtDirichletSeries_eq_X_derivative_mul_mobius,
    polynomialMobiusDirichletSeries_eq_inv]

/-- Every normalized factorization of the actual nonprincipal L-polynomial gives its
von Mangoldt power-sum identity, with no assumption on the factor sizes. -/
theorem polynomialDirichlet_power_sum_eq_neg_vonMangoldt_sum {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1)
    {ι : Type*} [Fintype ι] (α : ι → ℂ)
    (hfactor : polynomialDirichletPolynomial C χ = ∏ i, (1-Polynomial.C (α i)*X))
    (n : ℕ) (hn : 0< n) :
    (∑ i, α i^n) =
      -∑' f : MonicDegree F n, (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val) := by
  have hL : polynomialDirichletSeries C χ = ∏ i, (1-PowerSeries.C (α i)*PowerSeries.X) := by
    rw [polynomialDirichletSeries_eq_polynomial hC hχ,hfactor]
    change Polynomial.coeToPowerSeries.ringHom (∏ i, (1-Polynomial.C (α i)*X)) = _
    rw [map_prod]
    simp only [map_sub,map_one,map_mul,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C,Polynomial.coe_X]
  have he := powerSeries_coeff_X_logDerivative_of_factorization Finset.univ α
    (polynomialDirichletSeries C χ) hL n hn
  rw [←polynomialVonMangoldtDirichletSeries_eq_X_logDerivative,
    coeff_polynomialVonMangoldtDirichletSeries] at he
  exact (neg_eq_iff_eq_neg.mpr he).symm

/-- The power sum of inverses of actual roots, counted with multiplicity, is the
negative monic von Mangoldt character sum. -/
theorem polynomialDirichlet_inverse_root_power_sum {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) (n : ℕ) (hn : 0< n) :
    ((polynomialDirichletPolynomial C χ).roots.map (fun z => (z⁻¹)^n)).sum =
      -∑' f : MonicDegree F n, (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val) := by
  let p := polynomialDirichletPolynomial C χ
  let t := p.roots.toList
  have hp : p.coeff 0 = 1 := coeff_zero_polynomialDirichletPolynomial hC hχ
  have hprod : p = ∏ i : Fin t.length, (1-Polynomial.C ((t.get i)⁻¹)*X) := by
    rw [complex_polynomial_eq_prod_one_sub hp,
      ←List.prod_ofFn]
    change (p.roots.map (fun r => 1-Polynomial.C r⁻¹*X)).prod =
      (List.ofFn ((fun r : ℂ => 1-Polynomial.C r⁻¹*X) ∘ t.get)).prod
    rw [←List.map_ofFn,List.ofFn_get]
    change _ = (Multiset.map (fun r => 1-Polynomial.C r⁻¹*X) (t : Multiset ℂ)).prod
    simp only [t,Multiset.coe_toList]
  have hs := polynomialDirichlet_power_sum_eq_neg_vonMangoldt_sum hC hχ
    (fun i : Fin t.length => (t.get i)⁻¹) hprod n hn
  rw [←List.sum_ofFn] at hs
  change (List.ofFn ((fun z : ℂ => (z⁻¹)^n) ∘ t.get)).sum = _ at hs
  rw [←List.map_ofFn,List.ofFn_get] at hs
  change (Multiset.map (fun z => (z⁻¹)^n) (t : Multiset ℂ)).sum = _ at hs
  simpa only [t,Multiset.coe_toList] using hs

/-- Actual inverse-root witnesses and all positive power traces can be chosen together. -/
theorem exists_polynomialDirichlet_root_power_sums {C : F[X]} (hC : C.Monic)
    {χ : MulChar (AdjoinRoot C) ℂ} (hχ : χ ≠ 1) :
    ∃ r : ℕ, r ≤ C.natDegree-1 ∧ ∃ α : Fin r → ℂ,
      polynomialDirichletPolynomial C χ = ∏ i, (1-Polynomial.C (α i)*X) ∧
      (∀ i, ∃ z ∈ (polynomialDirichletPolynomial C χ).roots, α i=z⁻¹) ∧
      ∀ n : ℕ, 0< n → (∑ i, α i^n) =
        -∑' f : MonicDegree F n, (vonMangoldt f.val : ℂ)*χ (AdjoinRoot.mk C f.val) := by
  obtain ⟨r,hr,α,hprod,hroots⟩ := exists_complex_polynomial_prod_one_sub
    (coeff_zero_polynomialDirichletPolynomial hC hχ)
  refine ⟨r,?_,α,hprod,hroots,fun n hn =>
    polynomialDirichlet_power_sum_eq_neg_vonMangoldt_sum hC hχ α hprod n hn⟩
  have hd := natDegree_polynomialDirichletPolynomial_lt hC hχ
  omega

end
end ChowlaAndTwinPrimeOverFqT
