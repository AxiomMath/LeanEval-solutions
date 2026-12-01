module
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.CommonCoefficientAlgebra
open Complex
open scoped ComplexConjugate

/-- Dividing a normalized family is an identity also in the vanishing branch, provided
that vanishing comes from the genuine coefficient law. -/
lemma factor_division (z r : ℂ) (hzero : r=0 → z=0) : z=r*(z/r) := by
  by_cases hr : r=0
  · rw [hr,hzero hr,zero_mul]
  · field_simp

/-- Conjugating the exact twist identity gives one common transform and finite polynomial. -/
lemma finite_factor {κ : Type*} (s : Finset κ) (a χ ρ coeff : κ → ℂ) (r K : ℂ)
    (h : ∀i∈s,χ i*ρ i=r*coeff i) :
    (∑i∈s,(a i*conj (χ i))*(conj (ρ i)*K))=
      conj r*K*(∑i∈s,a i*conj (coeff i)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hc := congrArg (starRingEnd ℂ) (h i hi)
  simp only [map_mul] at hc
  calc
    _ = a i*(conj (χ i)*conj (ρ i))*K := by ring
    _ = _ := by rw [hc];ring

/-- The genuine squared density factors with no phase or sign assumptions. -/
lemma norm_sq_factor (r K P : ℂ) :
    ‖conj r*K*P‖^2=‖r‖^2*‖K‖^2*‖P‖^2 := by
  simp only [norm_mul,norm_conj,mul_pow]

end DirichletWeylBound.CommonCoefficientAlgebra
