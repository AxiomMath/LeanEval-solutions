module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourTensorHeckeArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomScalarLocal

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.FourTensorHeckeSigns
open Complex CharacterCRT BoundaryFourTensorRows BoundaryCharacterCRTProduct
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

/-- Actual equality of the odd multiplied signs lifts to all three original four tensors. -/
theorem signs (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (ψ : DirichletCharacter ℂ m) (K : ZMod m×ZMod m→ℂ)
    (hK : BoundaryScalarProjection.HasCharacter ψ K) (s : ℂ) (n : ℤ) (hn : n≠0)
    (H : conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))*
      BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) s n hn=
      conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))*
        BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) s (-n) (neg_ne_zero.mpr hn)) :
    let G := fun R : ZMod 4→ZMod 4→ℂ =>
      conj (χ (n:ZMod (4*m)))*BoundaryDivisorCoefficient.value (4*m)
        (fun c d=>BoundaryAtomTensor.value h (fun cd=>R cd.1 cd.2) K (c,d)) s n hn=
      conj (χ (n:ZMod (4*m)))*BoundaryDivisorCoefficient.value (4*m)
        (fun c d=>BoundaryAtomTensor.value h (fun cd=>R cd.1 cd.2) K (c,d)) s (-n) (neg_ne_zero.mpr hn)
    G zeroRow ∧ G unitRow ∧ G middleRow := by
  dsimp only
  by_cases he : (2:ℤ)∣n
  · rw [BoundaryFourCRTTwisted.multiplier_even h χ n he]
    simp only [zero_mul,and_self]
  · have hon : ¬(2:ℤ)∣-n := by simpa only [dvd_neg] using he
    have hm : conj (χ (n:ZMod (4*m)))*BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) s n hn=
      conj (χ (n:ZMod (4*m)))*BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) s (-n) (neg_ne_zero.mpr hn) := by
      rw [FourTensorHeckeArithmetic.multiplier h χ n]
      linear_combination (leftFactor (ZMod.chineseRemainder h) χ) (n:ZMod 4)*H
    rw [BoundaryFourCRTDivisor.zero h K s n hn he,
      BoundaryFourCRTDivisor.zero h K s (-n) (neg_ne_zero.mpr hn) hon,
      BoundaryFourCRTDivisor.unit h K s n hn he,
      BoundaryFourCRTDivisor.unit h K s (-n) (neg_ne_zero.mpr hn) hon,
      BoundaryFourCRTDivisor.middle h ψ K hK s n hn he,
      BoundaryFourCRTDivisor.middle h ψ K hK s (-n) (neg_ne_zero.mpr hn) hon]
    refine ⟨rfl,hm,?_⟩
    linear_combination (-(2:ℂ)^(-2*s))*ψ (2:ZMod m)*hm

/-- The scalar character of each genuine four tensor is the principal extension of the odd one. -/
theorem characters (h : (4:ℕ).Coprime m) (ψ : DirichletCharacter ℂ m)
    (K : ZMod m×ZMod m→ℂ) (hK : BoundaryScalarProjection.HasCharacter ψ K) :
    let G := fun R : ZMod 4→ZMod 4→ℂ => BoundaryScalarProjection.HasCharacter (FourInducingLift.lift ψ)
      (BoundaryAtomTensor.value h (fun cd=>R cd.1 cd.2) K)
    G zeroRow ∧ G unitRow ∧ G middleRow := by
  dsimp only
  rw [←FourInducingLift.principal_product h ψ]
  exact ⟨tensor_character (ZMod.chineseRemainder h) 1 ψ (fun cd=>zeroRow cd.1 cd.2) K
      BoundaryAtomScalarLocal.four_zero_character hK,
    tensor_character (ZMod.chineseRemainder h) 1 ψ (fun cd=>unitRow cd.1 cd.2) K
      BoundaryAtomScalarLocal.four_unit_character hK,
    tensor_character (ZMod.chineseRemainder h) 1 ψ (fun cd=>middleRow cd.1 cd.2) K
      BoundaryAtomScalarLocal.four_middle_character hK⟩

end DirichletWeylBound.FourTensorHeckeSigns
