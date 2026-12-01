module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.DivisorFactorization
public import LeanEval.Chowla.ChowlaDraft.MobiusDivisorSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-! The finite polynomial Vaughan identity (Appendix A.1). -/

namespace ChowlaAndTwinPrimeOverFqT

open UniqueFactorizationMonoid
open scoped Polynomial BigOperators Classical

noncomputable section

variable {F : Type*} [Field F]

/-- Monic divisors are finite over every field, by unique factorization. -/
theorem finite_monicDivisors_of_ne_zero {f : F[X]} (hf : f ≠ 0) :
    Finite (monicDivisors f) :=
  Finite.of_equiv ↥(Finset.Iic (normalizedFactors f))
    (monicDivisorsEquivSubmultisets hf).symm

/-- Dividing one monic factor converts product divisibility into ordinary divisibility. -/
theorem monic_product_dvd_iff_dvd_complement {f : F[X]} (hf : f.Monic)
    (g : monicDivisors f) (h : F[X]) :
    (g : F[X]) * h ∣ f ↔ h ∣ (monicDivisorComplement hf g : F[X]) := by
  constructor
  · intro hh
    exact (mul_dvd_mul_iff_left g.prop.1.ne_zero).mp
      (hh.trans (mul_monicDivisorComplement hf g).symm.dvd)
  · intro hh
    exact ((mul_dvd_mul_iff_left g.prop.1.ne_zero).mpr hh).trans
      (mul_monicDivisorComplement hf g).dvd

/-- The second factors of a product dividing f are divisors of the complement. -/
def monicProductDivisorFiberEquiv {f : F[X]} (hf : f.Monic)
    (g : monicDivisors f) :
    {h : monicDivisors f // (g : F[X]) * (h : F[X]) ∣ f} ≃
      monicDivisors (monicDivisorComplement hf g : F[X]) where
  toFun h := ⟨h.val.val, h.val.prop.1,
    (monic_product_dvd_iff_dvd_complement hf g _).mp h.prop⟩
  invFun h := ⟨⟨h.val, h.prop.1, h.prop.2.trans (monicDivisorComplement hf g).prop.2⟩,
    (monic_product_dvd_iff_dvd_complement hf g _).mpr h.prop.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Summing the second Möbius factor collapses to the final row. -/
theorem tsum_moebius_product_divisor_row {f : F[X]} (hf : f.Monic)
    (g : monicDivisors f) :
    (∑' h : monicDivisors f,
      if (g : F[X]) * (h : F[X]) ∣ f then moebius (h : F[X]) else 0) =
      if (g : F[X]) = f then 1 else 0 := by
  classical
  have heq : (monicDivisorComplement hf g : F[X]) = 1 ↔ (g : F[X]) = f := by
    constructor
    · intro h
      simpa only [h, mul_one] using mul_monicDivisorComplement hf g
    · intro h
      change f / (g : F[X]) = 1
      rw [h, EuclideanDomain.div_self hf.ne_zero]
  calc
    _ = ∑' h : {h : monicDivisors f // (g : F[X]) * (h : F[X]) ∣ f},
        moebius (h.val : F[X]) := by
      symm
      exact tsum_subtype {h : monicDivisors f | (g : F[X]) * (h : F[X]) ∣ f}
        (fun h => moebius (h : F[X]))
    _ = ∑' h : monicDivisors (monicDivisorComplement hf g : F[X]),
        moebius (h : F[X]) := by
      exact ((monicProductDivisorFiberEquiv hf g).tsum_eq
        (fun h => moebius (h : F[X])))
    _ = _ := by
      rw [tsum_moebius_monicDivisors (monicDivisorComplement hf g).prop.1]
      simp only [heq]

/-- The complete weighted row is supported only on the divisor f itself. -/
theorem tsum_moebius_product_divisor_weighted_row {f : F[X]} (hf : f.Monic)
    (g : monicDivisors f) :
    (∑' h : monicDivisors f, if (g : F[X]) * (h : F[X]) ∣ f then
      moebius (g : F[X]) * moebius (h : F[X]) else 0) =
      if (g : F[X]) = f then moebius f else 0 := by
  classical
  let _ := finite_monicDivisors_of_ne_zero hf.ne_zero
  let _ := Fintype.ofFinite (monicDivisors f)
  calc
    _ = moebius (g : F[X]) * (∑' h : monicDivisors f,
        if (g : F[X]) * (h : F[X]) ∣ f then moebius (h : F[X]) else 0) := by
      simp only [tsum_fintype, Finset.mul_sum, mul_ite, mul_zero]
    _ = _ := by
      rw [tsum_moebius_product_divisor_row hf g]
      split_ifs with h <;> simp [h]

/-- Möbius times Möbius times one is Möbius, as a finite divisor-pair sum. -/
theorem tsum_moebius_mul_moebius_product_divisors {f : F[X]} (hf : f.Monic) :
    (∑' g : monicDivisors f, ∑' h : monicDivisors f,
      if (g : F[X]) * (h : F[X]) ∣ f then
        moebius (g : F[X]) * moebius (h : F[X]) else 0) = moebius f := by
  classical
  let _ := finite_monicDivisors_of_ne_zero hf.ne_zero
  let _ := Fintype.ofFinite (monicDivisors f)
  simp_rw [tsum_moebius_product_divisor_weighted_row hf]
  rw [tsum_fintype]
  let top : monicDivisors f := ⟨f, hf, dvd_rfl⟩
  have heq (g : monicDivisors f) : (g : F[X]) = f ↔ g = top := by
    change g.val = top.val ↔ g = top
    exact Subtype.ext_iff.symm
  simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Rectangular inclusion-exclusion when the two short margins vanish. -/
theorem finite_vaughan_rectangle {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : ι → κ → ℤ) (P : ι → Prop) (Q : κ → Prop)
    (hrow : ∀ i, P i → ∑ j, W i j = 0)
    (hcol : ∀ j, Q j → ∑ i, W i j = 0) :
    (∑ i, ∑ j, W i j) =
      -(∑ i, ∑ j, if P i ∧ Q j then W i j else 0) +
        ∑ i, ∑ j, if ¬P i ∧ ¬Q j then W i j else 0 := by
  classical
  have hr : (∑ i, ∑ j, if P i then W i j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : P i
    · simp only [hi, ite_true]
      exact hrow i hi
    · simp [hi]
  have hc : (∑ i, ∑ j, if Q j then W i j else 0) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : Q j
    · simp only [hj, ite_true]
      exact hcol j hj
    · simp [hj]
  have hid : (∑ i, ∑ j, if ¬P i ∧ ¬Q j then W i j else 0) =
      (∑ i, ∑ j, W i j) - (∑ i, ∑ j, if P i then W i j else 0) -
        (∑ i, ∑ j, if Q j then W i j else 0) +
          (∑ i, ∑ j, if P i ∧ Q j then W i j else 0) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : P i <;> by_cases hj : Q j <;> simp [hi, hj]
  rw [hr, hc] at hid
  omega

/-- Polynomial Vaughan identity, with both variables on finite monic divisor carriers.
It holds over an arbitrary field, and allows either cutoff to be zero. -/
theorem moebius_vaughan_identity {f : F[X]} (hf : f.Monic) (α β : ℕ)
    (hcut : max α β < f.natDegree) :
    moebius f =
      -(∑' g : monicDivisors f, ∑' h : monicDivisors f,
        if (g : F[X]).natDegree ≤ α ∧ (h : F[X]).natDegree ≤ β ∧
            (g : F[X]) * (h : F[X]) ∣ f then
          moebius (g : F[X]) * moebius (h : F[X]) else 0) +
      ∑' g : monicDivisors f, ∑' h : monicDivisors f,
        if α < (g : F[X]).natDegree ∧ β < (h : F[X]).natDegree ∧
            (g : F[X]) * (h : F[X]) ∣ f then
          moebius (g : F[X]) * moebius (h : F[X]) else 0 := by
  classical
  let _ := finite_monicDivisors_of_ne_zero hf.ne_zero
  let _ := Fintype.ofFinite (monicDivisors f)
  let W (g h : monicDivisors f) : ℤ := if (g : F[X]) * (h : F[X]) ∣ f then
    moebius (g : F[X]) * moebius (h : F[X]) else 0
  have hrow (a : ℕ) (ha : a < f.natDegree) (g : monicDivisors f)
      (hg : (g : F[X]).natDegree ≤ a) : ∑ h, W g h = 0 := by
    have hgf : (g : F[X]) ≠ f := by
      intro heq
      rw [heq] at hg
      omega
    have hh := tsum_moebius_product_divisor_weighted_row hf g
    simpa only [W, tsum_fintype, hgf, ite_false] using hh
  have hcol (h : monicDivisors f) (hh : (h : F[X]).natDegree ≤ β) :
      ∑ g, W g h = 0 := by
    have hs : ∀ g, W g h = W h g := fun g => by simp only [W, mul_comm]
    simp_rw [hs]
    exact hrow β (lt_of_le_of_lt (le_max_right α β) hcut) h hh
  have hid := finite_vaughan_rectangle W
    (fun g : monicDivisors f => (g : F[X]).natDegree ≤ α)
    (fun h : monicDivisors f => (h : F[X]).natDegree ≤ β)
    (hrow α (lt_of_le_of_lt (le_max_left α β) hcut)) hcol
  have htotal := tsum_moebius_mul_moebius_product_divisors hf
  simp only [tsum_fintype] at htotal ⊢
  rw [← htotal]
  convert hid using 1
  simp only [W, not_le, ite_and]

end
end ChowlaAndTwinPrimeOverFqT
