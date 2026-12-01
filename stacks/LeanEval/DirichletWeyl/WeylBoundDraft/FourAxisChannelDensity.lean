module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourChannelCountingWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.DistinguishedBoundaryChannelDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourAxisChannelDensity
open Complex CharacterCRT CubicAFEIndex
open scoped ComplexConjugate
variable {m : ℕ} [NeZero m]

/-- Grouped pure-axis weight, retaining the actual level-4m denominator and m=1. -/
def weight (h : (4:ℕ).Coprime m) (χ ψq : DirichletCharacter ℂ (4*m)) (t : ℝ) : ℝ :=
  ‖(2*BoundaryAxisUnramified.normalization
    (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h) χ)) (1/2-I*(t:ℂ)))/
      ψq.LFunction (2*(1/2-I*(t:ℂ)))‖^2/(4*Real.pi)

/-- All three genuine four-rows over the original odd pure axis, including m=1. -/
theorem low_sum (h : (4:ℕ).Coprime m) (χ ψq : DirichletCharacter ℂ (4*m))
    (hχ : χ.IsPrimitive) (T t : ℝ) :
    let χm := rightFactor (ZMod.chineseRemainder h) χ
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ ψq
      (BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r)
        (fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character χm) cd.1 cd.2))
      (FourBoundaryBasisCore.mass r*(Nat.totient m:ℝ)) T p t)=
      if 0<t then (weight h χ ψq t:ℂ)*SpectralTest.lowTest T (t:ℂ)*
        ((‖χ.LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  dsimp only
  let χm := rightFactor (ZMod.chineseRemainder h) χ
  have hp := PureAxisInducing.data χm
  have H := FourTensorDensitySum.sum h χ ψq hχ (AxisTwistCharacters.character χm) 1 (χm^2)
    hp.1 hp.2.2.1 hp.2.2.2.1
    (fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character χm) cd.1 cd.2)
    (PureAxisInducing.hasCharacter χm)
    (2*BoundaryAxisUnramified.normalization (AxisTwistCharacters.character χm) (1/2-I*(t:ℂ))) _
    (AFEWeightedLowPacket.packet T χ) t ((1:ℝ)*Nat.totient m)
    (fun n hn=>by
      have hc : conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))=
          (rightFactor (ZMod.chineseRemainder h) χ)⁻¹ (n:ZMod m) := MulChar.star_apply' _ _
      simpa only [χm,hc,inv_one,mul_one] using PureAxisDivisorHecke.critical χm t n hn.ne')
    (fun n hn=>by simpa only [Int.cast_natCast] using
      PureAxisDivisorHecke.signs χm (1/2-I*(t:ℂ)) (n:ℤ) (by exact_mod_cast hn.ne'))
    (fun p=>AFEWeightedLowPacket.product T χ 1 2 (secondArgument_pos p) t)
  have hw (C : ℂ) : ((Nat.totient (4*m):ℝ)/(4*(Nat.totient m:ℝ)))/(2*Real.pi)*‖C‖^2=
      ‖C‖^2/(4*Real.pi) := by
    simpa only [Nat.cast_one,mul_one,one_mul] using FourChannelCountingWeight.value (b:=1) h C
  simpa only [hw,weight,AllCuspAFEAtomDensity.lowTerm,one_mul,
    FourInducingLift.lift,map_one,inv_one,mul_one] using H

/-- All three genuine four-rows over the original odd pure axis, including m=1. -/
theorem short_sum (h : (4:ℕ).Coprime m) (χ ψq : DirichletCharacter ℂ (4*m))
    (hχ : χ.IsPrimitive) (T Δ t : ℝ) :
    let χm := rightFactor (ZMod.chineseRemainder h) χ
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ ψq
      (BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r)
        (fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character χm) cd.1 cd.2))
      (FourBoundaryBasisCore.mass r*(Nat.totient m:ℝ)) T Δ p t)=
      if 0<t then (weight h χ ψq t:ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)*
        ((‖χ.LFunction (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  dsimp only
  let χm := rightFactor (ZMod.chineseRemainder h) χ
  have hp := PureAxisInducing.data χm
  have H := FourTensorDensitySum.sum h χ ψq hχ (AxisTwistCharacters.character χm) 1 (χm^2)
    hp.1 hp.2.2.1 hp.2.2.2.1
    (fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character χm) cd.1 cd.2)
    (PureAxisInducing.hasCharacter χm)
    (2*BoundaryAxisUnramified.normalization (AxisTwistCharacters.character χm) (1/2-I*(t:ℂ))) _
    (AFEWeightedShortPacket.packet T Δ χ) t ((1:ℝ)*Nat.totient m)
    (fun n hn=>by
      have hc : conj ((rightFactor (ZMod.chineseRemainder h) χ) (n:ZMod m))=
          (rightFactor (ZMod.chineseRemainder h) χ)⁻¹ (n:ZMod m) := MulChar.star_apply' _ _
      simpa only [χm,hc,inv_one,mul_one] using PureAxisDivisorHecke.critical χm t n hn.ne')
    (fun n hn=>by simpa only [Int.cast_natCast] using
      PureAxisDivisorHecke.signs χm (1/2-I*(t:ℂ)) (n:ℤ) (by exact_mod_cast hn.ne'))
    (fun p=>AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p) t)
  have hw (C : ℂ) : ((Nat.totient (4*m):ℝ)/(4*(Nat.totient m:ℝ)))/(2*Real.pi)*‖C‖^2=
      ‖C‖^2/(4*Real.pi) := by
    simpa only [Nat.cast_one,mul_one,one_mul] using FourChannelCountingWeight.value (b:=1) h C
  simpa only [hw,weight,AllCuspAFEAtomDensity.shortTerm,one_mul,
    FourInducingLift.lift,map_one,inv_one,mul_one] using H

end DirichletWeylBound.FourAxisChannelDensity
