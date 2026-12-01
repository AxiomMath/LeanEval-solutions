module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourTensorFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryScalarFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFourOddDivisor

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryFourCRTDivisor
open Complex BinaryThetaDivisorCoefficients BoundaryFourTensorRows BoundaryFourTensorFourier
variable {m : ℕ} [NeZero m]

lemma zero (h : (4:ℕ).Coprime m) (K : ZMod m×ZMod m→ℂ)
    (s : ℂ) (n : ℤ) (hn : n≠0) (ho : ¬(2:ℤ)∣n) :
    BoundaryDivisorCoefficient.value (4*m)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>zeroRow cd.1 cd.2) K (c,d)) s n hn=0 := by
  have hm0 : (m:ℤ)≠0 := by exact_mod_cast NeZero.ne m
  have hN := mul_ne_zero hn hm0
  have hO := BoundaryFourCrossFrequency.odd_product h ho
  have he : n*(4*m:ℕ)=(n*(m:ℤ))*4 := by push_cast;ring
  unfold BoundaryDivisorCoefficient.value
  simp only [Int.cast_neg]
  simp_rw [BoundaryFourTensorFourier.zero h]
  simp only [mul_ite,mul_zero,he]
  rw [SignedDivisorReindex.sum_multiples (n*(m:ℤ)) 4 hN (by norm_num)]
  apply Finset.sum_eq_zero
  intro d hd
  rw [mul_comm (n*(m:ℤ)) (4:ℤ),Int.mul_ediv_mul_of_pos _ _ (by norm_num)]
  rw [BoundaryFourCrossFrequency.ramanujan_odd
    (SignedDivisorUnits.odd_divisor_quotient hO ((mem_divisors _ _ _).mp hd)).2]
  simp only [zero_mul,mul_zero]

lemma unit (h : (4:ℕ).Coprime m) (K : ZMod m×ZMod m→ℂ)
    (s : ℂ) (n : ℤ) (hn : n≠0) (ho : ¬(2:ℤ)∣n) :
    BoundaryDivisorCoefficient.value (4*m)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>unitRow cd.1 cd.2) K (c,d)) s n hn=
      BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) s n hn := by
  have hm0 : (m:ℤ)≠0 := by exact_mod_cast NeZero.ne m
  have hN := mul_ne_zero hn hm0
  have hO := BoundaryFourCrossFrequency.odd_product h ho
  have he : n*(4*m:ℕ)=(n*(m:ℤ))*4 := by push_cast;ring
  unfold BoundaryDivisorCoefficient.value
  simp only [Int.cast_neg]
  simp_rw [BoundaryFourTensorFourier.unit h]
  simp only [he]
  calc
    _=∑c∈divisors ((n*(m:ℤ))*4) (mul_ne_zero hN (by norm_num)),
      if (4:ℤ)∣n*(m:ℤ)*4/c then
        (if ¬(2:ℤ)∣c then (↑|c|:ℂ)^(1-2*s)*factor h K c (n*(m:ℤ)*4/c) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      split_ifs <;> simp
    _=∑d∈divisors (n*(m:ℤ)) hN,
      if ¬(2:ℤ)∣d then (↑|d|:ℂ)^(1-2*s)*factor h K d (n*(m:ℤ)*4/d) else 0 :=
      SignedDivisorReindex.sum_frequency (n*(m:ℤ)) 4 hN (by norm_num) _
    _=_ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hD := (mem_divisors _ _ _).mp hd
      rw [ite_eq_left (SignedDivisorUnits.odd_divisor_quotient hO hD).1]
      rw [mul_comm (n*(m:ℤ)) (4:ℤ),Int.mul_ediv_assoc 4 hD,factor_four]

lemma factor_middle (h : (4:ℕ).Coprime m) (ψ : DirichletCharacter ℂ m)
    (K : ZMod m×ZMod m→ℂ) (hK : BoundaryScalarProjection.HasCharacter ψ K) (d k : ℤ) :
    factor h K (2*d) (2*k)=ψ (2:ZMod m)*
      BoundaryPartialFourier.value m (fun c d=>K (c,d)) (d:ZMod m) (-(k:ZMod m)) := by
  unfold factor
  rw [BoundaryFourCrossFrequency.frequency_two]
  have ht := BoundaryScalarFourier.value ψ K hK (BoundaryFourCrossFrequency.twoUnit h)
    (d:ZMod m) (-(k:ZMod m))
  simpa only [BoundaryFourCrossFrequency.twoUnit_coe,Int.cast_mul,Int.cast_ofNat] using ht

lemma middle (h : (4:ℕ).Coprime m) (ψ : DirichletCharacter ℂ m)
    (K : ZMod m×ZMod m→ℂ) (hK : BoundaryScalarProjection.HasCharacter ψ K)
    (s : ℂ) (n : ℤ) (hn : n≠0) (ho : ¬(2:ℤ)∣n) :
    BoundaryDivisorCoefficient.value (4*m)
      (fun c d=>BoundaryAtomTensor.value h (fun cd=>middleRow cd.1 cd.2) K (c,d)) s n hn=
      (-(2:ℂ)^(-2*s))*ψ (2:ZMod m)*BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) s n hn := by
  have hm0 : (m:ℤ)≠0 := by exact_mod_cast NeZero.ne m
  have hN := mul_ne_zero hn hm0
  have hO := BoundaryFourCrossFrequency.odd_product h ho
  have he : n*(4*m:ℕ)=(n*(m:ℤ))*4 := by push_cast;ring
  unfold BoundaryDivisorCoefficient.value
  simp only [Int.cast_neg]
  simp_rw [BoundaryFourTensorFourier.middle h]
  simp only [mul_ite,mul_zero,he]
  rw [SignedDivisorMiddle.sum (n*(m:ℤ)) hN]
  rw [←BoundaryFourOddDivisor.middle_factor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hD := (mem_divisors _ _ _).mp hd
  obtain ⟨hdO,hkO⟩ := SignedDivisorUnits.odd_divisor_quotient hO hD
  rw [ite_eq_left hdO]
  have hk : n*(m:ℤ)*4/(2*d)=2*(n*(m:ℤ)/d) := by
    rw [show n*(m:ℤ)*4=2*((n*(m:ℤ))*2) by ring,
      Int.mul_ediv_mul_of_pos _ _ (by norm_num),mul_comm (n*(m:ℤ)) (2:ℤ),Int.mul_ediv_assoc 2 hD]
  rw [hk,BoundaryFourCrossFrequency.ramanujan_twice_odd hkO,factor_middle h ψ K hK]
  have hp := BoundaryMixedNormalization.power 2 d (1-2*s)
  norm_num only [Nat.cast_ofNat,Int.cast_ofNat] at hp
  rw [hp]
  ring

end DirichletWeylBound.BoundaryFourCRTDivisor
