module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourSelectedChannelDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspFourDensityExchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourOriginalInducingData

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourSelectedAtomDensity
open Complex CharacterCRT FourBoundaryAtomFamily MixedInducingPair

/-- Transport an actual finite atom group to its literal row and genuine squared mass.
The original scalar is the principal four-lift, so the actual nonprincipal mask is absent. -/
theorem group {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m) (χ : DirichletCharacter ℂ (4*m))
    (ψm : DirichletCharacter ℂ m) (A : OddAtom h χ (FourInducingLift.lift ψm))
    (K : ZMod m×ZMod m→ℂ) (M : ℝ) (hA : A.val=K) (hM : BoundaryFiniteNorm.squared K=M)
    (P : ℕ→ℝ→ℝ→ℂ) (t : ℝ) :
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.term χ (FourInducingLift.lift ψm)
      (AllCuspFourAtomDensity.row h χ (FourInducingLift.lift ψm) (r,A))
      (mass h χ (FourInducingLift.lift ψm) (r,A))
      (P 2 (CubicAFEIndex.secondArgument p)) (P 1 (CubicAFEIndex.firstArgument p)) p t)=
    ∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.term χ (FourInducingLift.lift ψm)
      (BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r) K) (FourBoundaryBasisCore.mass r*M)
      (P 2 (CubicAFEIndex.secondArgument p)) (P 1 (CubicAFEIndex.firstArgument p)) p t := by
  simp only [AllCuspFourAtomDensity.row,(FourOriginalInducingData.lift_factors h ψm).1,
    ite_true,value,mass,hA,hM]

/-- Exact norm used for an actual mixed-row witness, without an assumed normalization. -/
theorem mixed_squared {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) :
    BoundaryFiniteNorm.squared (fun cd : ZMod (a*b)×ZMod (a*b)=>MixedDivisorHecke.row h χ cd.1 cd.2)=
      (b:ℝ)*Nat.totient (a*b) := by
  have H := BoundarySeparatedNorm.squared h (axisCharacter h χ) (transverseCharacter h χ)
  rw [BoundarySeparatedRow.mixed h hb] at H
  exact H

/-- The pure-axis norm includes the modulus-one endpoint. -/
theorem axis_squared {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    BoundaryFiniteNorm.squared
      (fun cd : ZMod m×ZMod m=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character χ) cd.1 cd.2)=
      Nat.totient m := by
  apply Complex.ofReal_injective
  rw [←BoundaryFiniteNorm.gram_self,FiniteRowScalarGram.axis_square,Complex.ofReal_natCast]

/-- Literal finite-index transverse group, with a genuine odd atom witness, equals
TWICE the original selected LOW density. -/
theorem transverse_low {b : ℕ} [NeZero b] (h : Nat.Coprime 1 b) (hb : 1<b)
    (h4 : (4:ℕ).Coprime (1*b)) (χ : DirichletCharacter ℂ (4*(1*b))) (hχ : χ.IsPrimitive)
    (A : OddAtom h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))))
    (hA : A.val=(fun cd=>MixedDivisorHecke.row h (rightFactor (ZMod.chineseRemainder h4) χ) cd.1 cd.2)) (T t : ℝ) :
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ)))
      (AllCuspFourAtomDensity.row h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A))
      (mass h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A)) T p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t else 0 := by
  change (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.term χ _ _ _
    ((AFEWeightedLowPacket.packet T χ) 2 (CubicAFEIndex.secondArgument p))
    ((AFEWeightedLowPacket.packet T χ) 1 (CubicAFEIndex.firstArgument p)) p t)=_
  rw [group h4 χ _ A _ _ hA (mixed_squared h hb _)]
  exact FourSelectedChannelDensity.transverse_low h hb h4 χ hχ T t

/-- Literal finite-index transverse group, with a genuine odd atom witness, equals
TWICE the original selected SHORT density. -/
theorem transverse_short {b : ℕ} [NeZero b] (h : Nat.Coprime 1 b) (hb : 1<b)
    (h4 : (4:ℕ).Coprime (1*b)) (χ : DirichletCharacter ℂ (4*(1*b))) (hχ : χ.IsPrimitive)
    (A : OddAtom h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))))
    (hA : A.val=(fun cd=>MixedDivisorHecke.row h (rightFactor (ZMod.chineseRemainder h4) χ) cd.1 cd.2)) (T Δ t : ℝ) :
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ)))
      (AllCuspFourAtomDensity.row h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A))
      (mass h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A)) T Δ p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t else 0 := by
  change (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.term χ _ _ _
    ((AFEWeightedShortPacket.packet T Δ χ) 2 (CubicAFEIndex.secondArgument p))
    ((AFEWeightedShortPacket.packet T Δ χ) 1 (CubicAFEIndex.firstArgument p)) p t)=_
  rw [group h4 χ _ A _ _ hA (mixed_squared h hb _)]
  exact FourSelectedChannelDensity.transverse_short h hb h4 χ hχ T Δ t

/-- Literal finite-index conductor group, with a genuine odd atom witness, equals
TWICE the original selected LOW density. -/
theorem conductor_low {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (h4 : (4:ℕ).Coprime (a*b)) (χ : DirichletCharacter ℂ (4*(a*b))) (hχ : χ.IsPrimitive)
    (ha : ((rightFactor (ZMod.chineseRemainder h4) χ)^2).conductor=a)
    (A : OddAtom h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))))
    (hA : A.val=(fun cd=>MixedDivisorHecke.row h (rightFactor (ZMod.chineseRemainder h4) χ) cd.1 cd.2)) (T t : ℝ) :
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ)))
      (AllCuspFourAtomDensity.row h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A))
      (mass h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A)) T p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0 := by
  change (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.term χ _ _ _
    ((AFEWeightedLowPacket.packet T χ) 2 (CubicAFEIndex.secondArgument p))
    ((AFEWeightedLowPacket.packet T χ) 1 (CubicAFEIndex.firstArgument p)) p t)=_
  rw [group h4 χ _ A _ _ hA (mixed_squared h hb _)]
  exact FourSelectedChannelDensity.conductor_low h hb h4 χ hχ ha T t

/-- Literal finite-index conductor group, with a genuine odd atom witness, equals
TWICE the original selected SHORT density. -/
theorem conductor_short {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (h4 : (4:ℕ).Coprime (a*b)) (χ : DirichletCharacter ℂ (4*(a*b))) (hχ : χ.IsPrimitive)
    (ha : ((rightFactor (ZMod.chineseRemainder h4) χ)^2).conductor=a)
    (A : OddAtom h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))))
    (hA : A.val=(fun cd=>MixedDivisorHecke.row h (rightFactor (ZMod.chineseRemainder h4) χ) cd.1 cd.2)) (T Δ t : ℝ) :
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ)))
      (AllCuspFourAtomDensity.row h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A))
      (mass h4 χ (FourInducingLift.lift (psi h (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A)) T Δ p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0 := by
  change (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.term χ _ _ _
    ((AFEWeightedShortPacket.packet T Δ χ) 2 (CubicAFEIndex.secondArgument p))
    ((AFEWeightedShortPacket.packet T Δ χ) 1 (CubicAFEIndex.firstArgument p)) p t)=_
  rw [group h4 χ _ A _ _ hA (mixed_squared h hb _)]
  exact FourSelectedChannelDensity.conductor_short h hb h4 χ hχ ha T Δ t

/-- Literal finite-index axis group, with a genuine odd atom witness, equals
TWICE the original selected LOW density. -/
theorem axis_low {m : ℕ} [NeZero m] (h4 : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    (hsq : (((rightFactor (ZMod.chineseRemainder h4) χ)⁻¹)^2).IsPrimitive)
    (A : OddAtom h4 χ (FourInducingLift.lift (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h4) χ))))
    (hA : A.val=(fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h4) χ)) cd.1 cd.2)) (T t : ℝ) :
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ (FourInducingLift.lift (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h4) χ)))
      (AllCuspFourAtomDensity.row h4 χ (FourInducingLift.lift (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A))
      (mass h4 χ (FourInducingLift.lift (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A)) T p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0 := by
  change (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.term χ _ _ _
    ((AFEWeightedLowPacket.packet T χ) 2 (CubicAFEIndex.secondArgument p))
    ((AFEWeightedLowPacket.packet T χ) 1 (CubicAFEIndex.firstArgument p)) p t)=_
  rw [group h4 χ _ A _ _ hA (axis_squared _)]
  exact FourSelectedChannelDensity.axis_low h4 χ hχ hsq T t

/-- Literal finite-index axis group, with a genuine odd atom witness, equals
TWICE the original selected SHORT density. -/
theorem axis_short {m : ℕ} [NeZero m] (h4 : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    (hsq : (((rightFactor (ZMod.chineseRemainder h4) χ)⁻¹)^2).IsPrimitive)
    (A : OddAtom h4 χ (FourInducingLift.lift (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h4) χ))))
    (hA : A.val=(fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h4) χ)) cd.1 cd.2)) (T Δ t : ℝ) :
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ (FourInducingLift.lift (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h4) χ)))
      (AllCuspFourAtomDensity.row h4 χ (FourInducingLift.lift (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A))
      (mass h4 χ (FourInducingLift.lift (AxisTwistCharacters.character (rightFactor (ZMod.chineseRemainder h4) χ))) (r,A)) T Δ p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0 := by
  change (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.term χ _ _ _
    ((AFEWeightedShortPacket.packet T Δ χ) 2 (CubicAFEIndex.secondArgument p))
    ((AFEWeightedShortPacket.packet T Δ χ) 1 (CubicAFEIndex.firstArgument p)) p t)=_
  rw [group h4 χ _ A _ _ hA (axis_squared _)]
  exact FourSelectedChannelDensity.axis_short h4 χ hχ hsq T Δ t

end DirichletWeylBound.FourSelectedAtomDensity
