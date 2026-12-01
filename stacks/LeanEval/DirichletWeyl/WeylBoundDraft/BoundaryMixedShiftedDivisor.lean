module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedDivisor
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedDivisorUnits

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryMixedShiftedDivisor
open Complex BinaryThetaDivisorCoefficients

/-- Exact finite shifted-Gauss expression for every axis character, with no primitive assumption. -/
lemma value {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n≠0) :
    BoundaryDivisorCoefficient.value (a*b) (BoundaryMixedFourier.row h κ η) s n hn=
      ∑d∈divisors n hn,(↑|(a:ℤ)*d|:ℂ)^(1-2*s)*
        ((gaussSum κ (ZMod.stdAddChar.mulShift (n/d : ZMod a))/(a:ℂ))*
          η⁻¹ ((a:ℤ)*d : ZMod b)) := by
  classical
  have ha0 : (a:ℤ)≠0 := by exact_mod_cast NeZero.ne a
  have hb0 : (b:ℤ)≠0 := by exact_mod_cast NeZero.ne b
  have hap : (0:ℤ)<a := by exact_mod_cast NeZero.pos a
  have hnab : n*(a*b:ℕ)=(n*(b:ℤ))*(a:ℤ) := by push_cast;ring
  unfold BoundaryDivisorCoefficient.value
  simp only [Int.cast_neg]
  simp_rw [BoundaryMixedFourier.negative_frequency h hb]
  simp only [mul_ite,mul_zero,hnab]
  rw [SignedDivisorReindex.sum_multiples (n*(b:ℤ)) (a:ℤ) (mul_ne_zero hn hb0) ha0]
  simp only [mul_comm (n*(b:ℤ)) (a:ℤ),Int.mul_ediv_mul_of_pos _ _ hap]
  rw [SignedDivisorReindex.sum_frequency n (b:ℤ) hn hb0]
  apply Finset.sum_congr rfl
  intro d hd
  rw [BoundaryMixedDivisor.quotient hb0 hn ((mem_divisors _ _ _).mp hd)]
  simp only [Int.cast_mul]

/-- Unit-frequency Gauss shifting needs no primitivity of the multiplicative character. -/
lemma gauss_unit {a : ℕ} [NeZero a] (κ : DirichletCharacter ℂ a) {k : ZMod a}
    (hk : IsUnit k) :
    gaussSum κ (ZMod.stdAddChar.mulShift k)=κ⁻¹ k*gaussSum κ ZMod.stdAddChar := by
  simpa only [hk.unit_spec] using gaussSum_mulShift_eq κ ZMod.stdAddChar hk.unit

lemma unramified {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b)
    (s : ℂ) (n : ℤ) (hn : n≠0) (hu : IsUnit (n : ZMod a)) :
    BoundaryDivisorCoefficient.value (a*b) (BoundaryMixedFourier.row h κ η) s n hn=
      ∑d∈divisors n hn,(↑|(a:ℤ)*d|:ℂ)^(1-2*s)*
        ((κ⁻¹ (n/d : ZMod a)*gaussSum κ ZMod.stdAddChar/(a:ℂ))*
          η⁻¹ ((a:ℤ)*d : ZMod b)) := by
  rw [value h hb]
  apply Finset.sum_congr rfl
  intro d hd
  rw [gauss_unit κ (SignedDivisorUnits.divisor_quotient hu ((mem_divisors _ _ _).mp hd)).2]

end DirichletWeylBound.BoundaryMixedShiftedDivisor
