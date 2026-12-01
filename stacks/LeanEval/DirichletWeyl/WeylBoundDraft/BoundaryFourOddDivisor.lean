module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryDivisorRamanujan
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SignedDivisorUnits

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryFourOddDivisor
open Complex BinaryThetaDivisorCoefficients BoundaryFourTensorRows

lemma zero (s : ℂ) (n : ℤ) (hn : n≠0) (ho : ¬(2:ℤ)∣n) :
    BoundaryDivisorCoefficient.value 4 zeroRow s n hn=0 := by
  rw [BoundaryDivisorRamanujan.four_zero]
  unfold BoundaryDivisorRamanujan.fourZero
  apply Finset.sum_eq_zero
  intro d hd
  have h2 := (SignedDivisorUnits.odd_divisor_quotient ho ((mem_divisors _ _ _).mp hd)).2
  have h4 : ¬(4:ℤ)∣n/d := fun h=>h2 ((by norm_num : (2:ℤ)∣4).trans h)
  simp only [h2,h4,ite_false,mul_zero]

lemma unit (s : ℂ) (n : ℤ) (hn : n≠0) (ho : ¬(2:ℤ)∣n) :
    BoundaryDivisorCoefficient.value 4 unitRow s n hn=
      ∑d∈divisors n hn,(↑|d|:ℂ)^(1-2*s) := by
  rw [BoundaryDivisorRamanujan.four_unit]
  unfold BoundaryDivisorRamanujan.fourUnit
  apply Finset.sum_congr rfl
  intro d hd
  rw [ite_eq_left (SignedDivisorUnits.odd_divisor_quotient ho ((mem_divisors _ _ _).mp hd)).1]

lemma middle_factor (s : ℂ) : -(2:ℂ)^(1-2*s)/2=-(2:ℂ)^(-2*s) := by
  have he : 1-2*s=1+(-2*s) := by ring
  rw [he,Complex.cpow_add _ _ (by norm_num : (2:ℂ)≠0),Complex.cpow_one]
  ring

/-- The original independent middle row has its exact nonzero signed normalization on odd modes. -/
lemma middle (s : ℂ) (n : ℤ) (hn : n≠0) (ho : ¬(2:ℤ)∣n) :
    BoundaryDivisorCoefficient.value 4 middleRow s n hn=
      (-(2:ℂ)^(-2*s))*∑d∈divisors n hn,(↑|d|:ℂ)^(1-2*s) := by
  rw [BoundaryDivisorRamanujan.four_middle]
  unfold BoundaryDivisorRamanujan.fourMiddle
  rw [←middle_factor,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  obtain ⟨hd2,hk2⟩ := SignedDivisorUnits.odd_divisor_quotient ho ((mem_divisors _ _ _).mp hd)
  rw [ite_eq_left hd2,ite_eq_right hk2]
  have hp := BoundaryMixedNormalization.power 2 d (1-2*s)
  norm_num only [Nat.cast_ofNat,Int.cast_ofNat] at hp
  rw [hp]
  ring

end DirichletWeylBound.BoundaryFourOddDivisor
