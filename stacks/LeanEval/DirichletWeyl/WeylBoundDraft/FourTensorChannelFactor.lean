module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourBoundaryBasisCore
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourTensorHeckeSigns
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryChannelDensityNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourTensorChannelFactor
open Complex CharacterCRT BoundaryCharacterCRTProduct BoundaryFourTensorRows
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

/-- Exact four-stratum scalar, retaining the original level denominator. -/
def scalar (ψq : DirichletCharacter ℂ (4*m)) (ψm : DirichletCharacter ℂ m)
    (S : ℂ) (t : ℝ) (r : Fin 3) : ℂ :=
  ![0,S/ψq.LFunction (2*(1/2-I*(t:ℂ))),
    ((-(2:ℂ)^(-2*(1/2-I*(t:ℂ))))*ψm (2:ZMod m)*S)/
      ψq.LFunction (2*(1/2-I*(t:ℂ)))] r

/-- Literal original even-channel factors for all three four-rows, from the genuine
odd signed arithmetic identities; neither the original-q twist nor denominator changes. -/
theorem factor (h : (4:ℕ).Coprime m) (χ ψq : DirichletCharacter ℂ (4*m))
    (ψm θ : DirichletCharacter ℂ m) (K : ZMod m×ZMod m→ℂ)
    (hK : BoundaryScalarProjection.HasCharacter ψm K) (t : ℝ) (n : ℕ) (hn : 0<n) (S : ℂ)
    (hC : (n:ℂ)^(-I*(t:ℂ))*(conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))*
      BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
        (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')))=
      S*EisensteinHecke.coefficient m θ t n)
    (hS : conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))*
      BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
        (n:ℤ) (by exact_mod_cast hn.ne')=
      conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))*
        BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
          (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')))
    (r : Fin 3) :
    AllCuspEvenAtomGram.factor χ ψq (BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r) K)
      t n hn=scalar ψq ψm S t r*EisensteinHecke.coefficient (4*m)
        (character (ZMod.chineseRemainder h) (leftFactor (ZMod.chineseRemainder h) χ) θ) t n := by
  have HC := FourTensorHeckeArithmetic.critical h χ ψm θ K hK t n hn.ne' S hC
  have HS := FourTensorHeckeSigns.signs h χ ψm K hK (1/2-I*(t:ℂ)) (n:ℤ)
    (by exact_mod_cast hn.ne') (by simpa only [Int.cast_natCast] using hS)
  dsimp only at HC HS
  simp only [Int.cast_natCast] at HS
  have hc : conj (χ (n:ZMod (4*m)))=χ⁻¹ (n:ZMod (4*m)) := MulChar.star_apply' χ _
  rw [hc] at HC
  fin_cases r
  · change AllCuspEvenAtomGram.factor χ ψq
      (BoundaryAtomTensor.value h (fun cd=>zeroRow cd.1 cd.2) K) t n hn=0*_
    have H := BoundaryChannelDensityNormalization.factor_of_signed χ ψq
      (character (ZMod.chineseRemainder h) (leftFactor (ZMod.chineseRemainder h) χ) θ) _ 0 t n hn HS.1
      (by simpa only [zero_mul] using HC.1)
    simpa only [zero_div] using H
  · exact BoundaryChannelDensityNormalization.factor_of_signed χ ψq _ _ S t n hn HS.2.1 HC.2.1
  · exact BoundaryChannelDensityNormalization.factor_of_signed χ ψq _ _
      ((-(2:ℂ)^(-2*(1/2-I*(t:ℂ))))*ψm (2:ZMod m)*S) t n hn HS.2.2 HC.2.2

end DirichletWeylBound.FourTensorChannelFactor
