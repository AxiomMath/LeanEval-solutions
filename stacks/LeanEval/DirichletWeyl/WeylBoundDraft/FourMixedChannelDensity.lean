module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourChannelCountingWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.DistinguishedBoundaryChannelDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedAtomScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourMixedChannelDensity
open Complex CharacterCRT MixedInducingPair CubicAFEIndex
open scoped ComplexConjugate
variable {a b : ℕ} [NeZero a] [NeZero b]

/-- Original-q grouped mixed density weight; all three four-strata have already been summed. -/
def weight (h : a.Coprime b) (h4 : (4:ℕ).Coprime (a*b))
    (χ ψq : DirichletCharacter ℂ (4*(a*b))) (t : ℝ) : ℝ :=
  ‖(2*BoundaryMixedLSeries.normalization (axisCharacter h (rightFactor (ZMod.chineseRemainder h4) χ))
    (transverseCharacter h (rightFactor (ZMod.chineseRemainder h4) χ)) (1/2-I*(t:ℂ)))/
      ψq.LFunction (2*(1/2-I*(t:ℂ)))‖^2/(4*Real.pi*b)

/-- The original LOW cubic density summed over all three actual four-rows. -/
theorem low_sum (h : a.Coprime b) (hb : 1<b) (h4 : (4:ℕ).Coprime (a*b))
    (χ ψq : DirichletCharacter ℂ (4*(a*b))) (hχ : χ.IsPrimitive) (T t : ℝ) :
    let χm := rightFactor (ZMod.chineseRemainder h4) χ
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ ψq
      (BoundaryAtomTensor.value h4 (FourBoundaryBasisCore.row r)
        (fun cd=>MixedDivisorHecke.row h χm cd.1 cd.2))
      (FourBoundaryBasisCore.mass r*((b:ℝ)*(Nat.totient (a*b):ℝ))) T p t)=
      if 0<t then (weight h h4 χ ψq t:ℂ)*SpectralTest.lowTest T (t:ℂ)*
        ((‖(χ*(FourInducingLift.lift (mu h χm))⁻¹).LFunction
          (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  dsimp only
  let χm := rightFactor (ZMod.chineseRemainder h4) χ
  have H := FourTensorDensitySum.sum h4 χ ψq hχ (psi h χm) (mu h χm) (nu h χm)
    (pair h χm) (level h χm) (even h χm).1 (fun cd=>MixedDivisorHecke.row h χm cd.1 cd.2)
    (MixedAtomScalar.hasCharacter h χm)
    (2*BoundaryMixedLSeries.normalization (axisCharacter h χm) (transverseCharacter h χm)
      (1/2-I*(t:ℂ))) _ (AFEWeightedLowPacket.packet T χ) t ((b:ℝ)*Nat.totient (a*b))
    (fun n hn=>by
      have hc : conj ((rightFactor (ZMod.chineseRemainder h4) χ) (n:ZMod (a*b)))=
          (rightFactor (ZMod.chineseRemainder h4) χ)⁻¹ (n:ZMod (a*b)) := MulChar.star_apply' _ _
      simpa only [χm,hc] using MixedDivisorHecke.critical_coefficient h hb χm t n hn.ne')
    (fun n hn=>by simpa only [Int.cast_natCast] using
      MixedDivisorSigns.equal h hb χm (1/2-I*(t:ℂ)) (n:ℤ) (by exact_mod_cast hn.ne'))
    (fun p=>AFEWeightedLowPacket.product T χ 1 2 (secondArgument_pos p) t)
  simpa only [FourChannelCountingWeight.value (b:=b) h4,weight,AllCuspAFEAtomDensity.lowTerm] using H

/-- The original SHORT cubic density summed over all three actual four-rows. -/
theorem short_sum (h : a.Coprime b) (hb : 1<b) (h4 : (4:ℕ).Coprime (a*b))
    (χ ψq : DirichletCharacter ℂ (4*(a*b))) (hχ : χ.IsPrimitive) (T Δ t : ℝ) :
    let χm := rightFactor (ZMod.chineseRemainder h4) χ
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ ψq
      (BoundaryAtomTensor.value h4 (FourBoundaryBasisCore.row r)
        (fun cd=>MixedDivisorHecke.row h χm cd.1 cd.2))
      (FourBoundaryBasisCore.mass r*((b:ℝ)*(Nat.totient (a*b):ℝ))) T Δ p t)=
      if 0<t then (weight h h4 χ ψq t:ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)*
        ((‖(χ*(FourInducingLift.lift (mu h χm))⁻¹).LFunction
          (CompletedKernel.centralPoint t)‖^6:ℝ):ℂ) else 0 := by
  dsimp only
  let χm := rightFactor (ZMod.chineseRemainder h4) χ
  have H := FourTensorDensitySum.sum h4 χ ψq hχ (psi h χm) (mu h χm) (nu h χm)
    (pair h χm) (level h χm) (even h χm).1 (fun cd=>MixedDivisorHecke.row h χm cd.1 cd.2)
    (MixedAtomScalar.hasCharacter h χm)
    (2*BoundaryMixedLSeries.normalization (axisCharacter h χm) (transverseCharacter h χm)
      (1/2-I*(t:ℂ))) _ (AFEWeightedShortPacket.packet T Δ χ) t ((b:ℝ)*Nat.totient (a*b))
    (fun n hn=>by
      have hc : conj ((rightFactor (ZMod.chineseRemainder h4) χ) (n:ZMod (a*b)))=
          (rightFactor (ZMod.chineseRemainder h4) χ)⁻¹ (n:ZMod (a*b)) := MulChar.star_apply' _ _
      simpa only [χm,hc] using MixedDivisorHecke.critical_coefficient h hb χm t n hn.ne')
    (fun n hn=>by simpa only [Int.cast_natCast] using
      MixedDivisorSigns.equal h hb χm (1/2-I*(t:ℂ)) (n:ℤ) (by exact_mod_cast hn.ne'))
    (fun p=>AFEWeightedShortPacket.product T Δ χ 1 2 (secondArgument_pos p) t)
  simpa only [FourChannelCountingWeight.value (b:=b) h4,weight,AllCuspAFEAtomDensity.shortTerm] using H

end DirichletWeylBound.FourMixedChannelDensity
