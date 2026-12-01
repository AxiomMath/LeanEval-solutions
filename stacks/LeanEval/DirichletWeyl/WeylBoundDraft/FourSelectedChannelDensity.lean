module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourSelectedChannelNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourSelectedChannelDensity
open Complex CharacterCRT MixedInducingPair FourSelectedChannelNormalization

/-- Exact grouped transverse LOW density: all three genuine four-rows give
TWICE the original selected density, with its positive cutoff unchanged. -/
theorem transverse_low {b : ℕ} [NeZero b] (h : Nat.Coprime 1 b) (hb : 1<b)
    (h4 : (4:ℕ).Coprime (1*b)) (χ : DirichletCharacter ℂ (4*(1*b)))
    (hχ : χ.IsPrimitive) (T t : ℝ) :
    let χm := rightFactor (ZMod.chineseRemainder h4) χ
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ (FourInducingLift.lift (psi h χm))
      (BoundaryAtomTensor.value h4 (FourBoundaryBasisCore.row r) (fun cd=>MixedDivisorHecke.row h χm cd.1 cd.2))
      (FourBoundaryBasisCore.mass r*((b:ℝ)*(Nat.totient (1*b):ℝ))) T p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t else 0 := by
  dsimp only
  rw [FourMixedChannelDensity.low_sum h hb h4 χ _ hχ]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,FourSelectedChannelNormalization.transverse_weight h h4 χ ht,
      FourSelectedChannelNormalization.transverse_twist h h4 χ]
    simp only [InfiniteWeightedAFESpectral.sixth,FrickeOrientedMoment.naturalSixth]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

/-- Exact grouped transverse SHORT density: all three genuine four-rows give
TWICE the original selected density, with its positive cutoff unchanged. -/
theorem transverse_short {b : ℕ} [NeZero b] (h : Nat.Coprime 1 b) (hb : 1<b)
    (h4 : (4:ℕ).Coprime (1*b)) (χ : DirichletCharacter ℂ (4*(1*b)))
    (hχ : χ.IsPrimitive) (T Δ t : ℝ) :
    let χm := rightFactor (ZMod.chineseRemainder h4) χ
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ (FourInducingLift.lift (psi h χm))
      (BoundaryAtomTensor.value h4 (FourBoundaryBasisCore.row r) (fun cd=>MixedDivisorHecke.row h χm cd.1 cd.2))
      (FourBoundaryBasisCore.mass r*((b:ℝ)*(Nat.totient (1*b):ℝ))) T Δ p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t else 0 := by
  dsimp only
  rw [FourMixedChannelDensity.short_sum h hb h4 χ _ hχ]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,FourSelectedChannelNormalization.transverse_weight h h4 χ ht,
      FourSelectedChannelNormalization.transverse_twist h h4 χ]
    simp only [InfiniteWeightedShortAFESpectral.sixth,FrickeOrientedMoment.naturalSixth]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

/-- Exact grouped conductor LOW density: all three genuine four-rows give
TWICE the original selected density, with its positive cutoff unchanged. -/
theorem conductor_low {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (h4 : (4:ℕ).Coprime (a*b)) (χ : DirichletCharacter ℂ (4*(a*b))) (hχ : χ.IsPrimitive)
    (ha : ((rightFactor (ZMod.chineseRemainder h4) χ)^2).conductor=a) (T t : ℝ) :
    let χm := rightFactor (ZMod.chineseRemainder h4) χ
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ (FourInducingLift.lift (psi h χm))
      (BoundaryAtomTensor.value h4 (FourBoundaryBasisCore.row r) (fun cd=>MixedDivisorHecke.row h χm cd.1 cd.2))
      (FourBoundaryBasisCore.mass r*((b:ℝ)*(Nat.totient (a*b):ℝ))) T p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0 := by
  dsimp only
  rw [FourMixedChannelDensity.low_sum h hb h4 χ _ hχ]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,conductor_weight h h4 χ ha,
      conductor_twist h h4 χ ha]
    simp only [InfiniteWeightedAFESpectral.sixth,FrickeOrientedMoment.naturalSixth,
      FrickeOrientedMoment.norm_inverse_central,neg_neg,ofReal_neg,SpectralTest.lowTest_even]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

/-- Exact grouped conductor SHORT density: all three genuine four-rows give
TWICE the original selected density, with its positive cutoff unchanged. -/
theorem conductor_short {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (h4 : (4:ℕ).Coprime (a*b)) (χ : DirichletCharacter ℂ (4*(a*b))) (hχ : χ.IsPrimitive)
    (ha : ((rightFactor (ZMod.chineseRemainder h4) χ)^2).conductor=a) (T Δ t : ℝ) :
    let χm := rightFactor (ZMod.chineseRemainder h4) χ
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ (FourInducingLift.lift (psi h χm))
      (BoundaryAtomTensor.value h4 (FourBoundaryBasisCore.row r) (fun cd=>MixedDivisorHecke.row h χm cd.1 cd.2))
      (FourBoundaryBasisCore.mass r*((b:ℝ)*(Nat.totient (a*b):ℝ))) T Δ p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0 := by
  dsimp only
  rw [FourMixedChannelDensity.short_sum h hb h4 χ _ hχ]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,conductor_weight h h4 χ ha,
      conductor_twist h h4 χ ha]
    simp only [InfiniteWeightedShortAFESpectral.sixth,FrickeOrientedMoment.naturalSixth,
      FrickeOrientedMoment.norm_inverse_central,neg_neg,ofReal_neg,AdmissibleShortTest.even]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

/-- Exact grouped axis LOW density: all three genuine four-rows give
TWICE the original selected density, with its positive cutoff unchanged. -/
theorem axis_low {m : ℕ} [NeZero m] (h4 : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    (hsq : (((rightFactor (ZMod.chineseRemainder h4) χ)⁻¹)^2).IsPrimitive) (T t : ℝ) :
    let χm := rightFactor (ZMod.chineseRemainder h4) χ
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ (FourInducingLift.lift (AxisTwistCharacters.character χm))
      (BoundaryAtomTensor.value h4 (FourBoundaryBasisCore.row r) (fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character χm) cd.1 cd.2))
      (FourBoundaryBasisCore.mass r*(Nat.totient m:ℝ)) T p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0 := by
  dsimp only
  rw [FourAxisChannelDensity.low_sum h4 χ _ hχ]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,axis_weight h4 χ hsq]
    simp only [InfiniteWeightedAFESpectral.sixth,FrickeOrientedMoment.naturalSixth,
      FrickeOrientedMoment.norm_inverse_central,neg_neg,ofReal_neg,SpectralTest.lowTest_even]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

/-- Exact grouped axis SHORT density: all three genuine four-rows give
TWICE the original selected density, with its positive cutoff unchanged. -/
theorem axis_short {m : ℕ} [NeZero m] (h4 : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    (hsq : (((rightFactor (ZMod.chineseRemainder h4) χ)⁻¹)^2).IsPrimitive) (T Δ t : ℝ) :
    let χm := rightFactor (ZMod.chineseRemainder h4) χ
    (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ (FourInducingLift.lift (AxisTwistCharacters.character χm))
      (BoundaryAtomTensor.value h4 (FourBoundaryBasisCore.row r) (fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character χm) cd.1 cd.2))
      (FourBoundaryBasisCore.mass r*(Nat.totient m:ℝ)) T Δ p t)=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0 := by
  dsimp only
  rw [FourAxisChannelDensity.short_sum h4 χ _ hχ]
  by_cases ht : 0<t
  · rw [ite_eq_left ht,ite_eq_left ht,axis_weight h4 χ hsq]
    simp only [InfiniteWeightedShortAFESpectral.sixth,FrickeOrientedMoment.naturalSixth,
      FrickeOrientedMoment.norm_inverse_central,neg_neg,ofReal_neg,AdmissibleShortTest.even]
    push_cast
    ring
  · rw [ite_eq_right ht,ite_eq_right ht]

end DirichletWeylBound.FourSelectedChannelDensity
