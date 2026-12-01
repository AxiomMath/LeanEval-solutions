module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundarySeparatedNorm

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BoundaryFourTensorNorm
open Classical Complex BoundaryFiniteNorm BoundaryFourTensorRows

/-- The original finite CRT tensor has the product counting norm. -/
lemma tensor {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (A : ZMod m×ZMod m→ℂ) (B : ZMod n×ZMod n→ℂ) :
    squared (BoundaryAtomTensor.value h A B)=squared A*squared B := by
  apply Complex.ofReal_injective
  rw [←gram_self]
  change FiniteRowScalarGram.value
    (fun c d=>A ((ZMod.chineseRemainder h c).1,(ZMod.chineseRemainder h d).1)*
      B ((ZMod.chineseRemainder h c).2,(ZMod.chineseRemainder h d).2))
    (fun c d=>A ((ZMod.chineseRemainder h c).1,(ZMod.chineseRemainder h d).1)*
      B ((ZMod.chineseRemainder h c).2,(ZMod.chineseRemainder h d).2))=_
  rw [FiniteRowScalarGram.tensor h (fun c d=>A (c,d)) (fun c d=>A (c,d))
    (fun c d=>B (c,d)) (fun c d=>B (c,d)),gram_self,gram_self,Complex.ofReal_mul]

lemma four_squared :
    squared (fun cd : ZMod 4×ZMod 4=>zeroRow cd.1 cd.2)=2 ∧
    squared (fun cd : ZMod 4×ZMod 4=>unitRow cd.1 cd.2)=8 ∧
    squared (fun cd : ZMod 4×ZMod 4=>middleRow cd.1 cd.2)=2 := by
  constructor
  · apply Complex.ofReal_injective
    rw [←gram_self,FiniteRowScalarGram.four_zero_square,Complex.ofReal_ofNat]
  · constructor
    · apply Complex.ofReal_injective
      rw [←gram_self,FiniteRowScalarGram.four_unit_square,Complex.ofReal_ofNat]
    · apply Complex.ofReal_injective
      rw [←gram_self,FiniteRowScalarGram.four_middle_square,Complex.ofReal_ofNat]

/-- All three distinct modulus-four strata retain their actual norms under a general tensor. -/
lemma four_tensor {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m) (K : ZMod m×ZMod m→ℂ) :
    squared (BoundaryAtomTensor.value h (fun cd : ZMod 4×ZMod 4=>zeroRow cd.1 cd.2) K)=2*squared K ∧
    squared (BoundaryAtomTensor.value h (fun cd : ZMod 4×ZMod 4=>unitRow cd.1 cd.2) K)=8*squared K ∧
    squared (BoundaryAtomTensor.value h (fun cd : ZMod 4×ZMod 4=>middleRow cd.1 cd.2) K)=2*squared K := by
  simp only [tensor,four_squared.1,four_squared.2.1,four_squared.2.2,and_self]

/-- Exact four-times-odd separated masses, also valid when the odd modulus is one. -/
lemma four_separated {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (h4 : (4:ℕ).Coprime (a*b)) (κ : DirichletCharacter ℂ a) (η : DirichletCharacter ℂ b) :
    let K : ZMod (a*b)×ZMod (a*b)→ℂ := fun cd=>BoundarySeparatedRow.row h κ η cd.1 cd.2
    squared (BoundaryAtomTensor.value h4 (fun cd : ZMod 4×ZMod 4=>zeroRow cd.1 cd.2) K)=
      2*((b:ℝ)*(Nat.totient (a*b):ℝ)) ∧
    squared (BoundaryAtomTensor.value h4 (fun cd : ZMod 4×ZMod 4=>unitRow cd.1 cd.2) K)=
      8*((b:ℝ)*(Nat.totient (a*b):ℝ)) ∧
    squared (BoundaryAtomTensor.value h4 (fun cd : ZMod 4×ZMod 4=>middleRow cd.1 cd.2) K)=
      2*((b:ℝ)*(Nat.totient (a*b):ℝ)) := by
  dsimp only
  simpa only [BoundarySeparatedNorm.squared] using
    four_tensor h4 (fun cd=>BoundarySeparatedRow.row h κ η cd.1 cd.2)

end DirichletWeylBound.BoundaryFourTensorNorm
