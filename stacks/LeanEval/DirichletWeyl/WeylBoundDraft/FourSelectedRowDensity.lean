module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourSelectedChannelDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompositeBoundaryAtomMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourSelectedRowDensity
open Complex CharacterCRT CompositeBoundaryAtomRows CompositeBoundaryAtomMass
open MixedInducingPair OddCompositeBoundaryAtoms

/-- All three genuine four-rows, with original scalar and squared odd-row mass. -/
def low {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (ψ : DirichletCharacter ℂ m)
    (K : ZMod m×ZMod m→ℂ) (T t : ℝ) : ℂ :=
  ∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ (FourInducingLift.lift ψ)
    (BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r) K)
    (FourBoundaryBasisCore.mass r*BoundaryFiniteNorm.squared K) T p t

lemma transverse_low {m : ℕ} [NeZero m] (hm : 1<m) (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (T t : ℝ) :
    low h χ ((rightFactor (ZMod.chineseRemainder h) χ)^2)
      (transverseRow (rightFactor (ZMod.chineseRemainder h) χ)) T t=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t else 0 := by
  have H [NeZero (1*m)] (h' : (4:ℕ).Coprime (1*m))
      (χ' : DirichletCharacter ℂ (4*(1*m))) (hp : χ'.IsPrimitive) :
      (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.lowTerm χ'
        (FourInducingLift.lift ((rightFactor (ZMod.chineseRemainder h') χ')^2))
        (BoundaryAtomTensor.value h' (FourBoundaryBasisCore.row r)
          (transverseRow (rightFactor (ZMod.chineseRemainder h') χ')))
        (FourBoundaryBasisCore.mass r*((m:ℝ)*Nat.totient (1*m))) T p t)=
        if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ' t else 0 := by
    have H' := FourSelectedChannelDensity.transverse_low (Nat.coprime_one_left m) hm h' χ' hp T t
    dsimp only at H'
    rw [←OddCompositeBoundaryAtoms.mixed_original _ hm,mixed_left_one,
      DistinguishedBoundaryChannelDensity.transverse_psi] at H'
    exact H'
  generalize hN : 1*m=N at H
  rw [Nat.one_mul] at hN
  subst N
  unfold low
  rw [transverse_mass]
  exact H h χ hχ

lemma axis_low {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    (hsq : (((rightFactor (ZMod.chineseRemainder h) χ)⁻¹)^2).IsPrimitive) (T t : ℝ) :
    low h χ (((rightFactor (ZMod.chineseRemainder h) χ)⁻¹)^2)
      (axisRow (rightFactor (ZMod.chineseRemainder h) χ)) T t=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0 := by
  unfold low
  rw [axis_mass]
  exact FourSelectedChannelDensity.axis_low h χ hχ hsq T t

lemma mixed_low {a b : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) (hb : 1<b)
    (h : (4:ℕ).Coprime (a*b)) (χ : DirichletCharacter ℂ (4*(a*b))) (hχ : χ.IsPrimitive)
    (ha : ((rightFactor (ZMod.chineseRemainder h) χ)^2).conductor=a) (T t : ℝ) :
    low h χ (((rightFactor (ZMod.chineseRemainder h) χ)⁻¹)^2)
      (mixedRow hab (rightFactor (ZMod.chineseRemainder h) χ)) T t=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t) else 0 := by
  unfold low
  rw [mixed_mass,OddCompositeBoundaryAtoms.mixed_original hab hb,
    ←ConductorSelectedChannel.scalar_character hab _ ha]
  exact FourSelectedChannelDensity.conductor_low hab hb h χ hχ ha T t

/-- All three genuine four-rows, with original scalar and squared odd-row mass. -/
def short {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (ψ : DirichletCharacter ℂ m)
    (K : ZMod m×ZMod m→ℂ) (T Δ t : ℝ) : ℂ :=
  ∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ (FourInducingLift.lift ψ)
    (BoundaryAtomTensor.value h (FourBoundaryBasisCore.row r) K)
    (FourBoundaryBasisCore.mass r*BoundaryFiniteNorm.squared K) T Δ p t

lemma transverse_short {m : ℕ} [NeZero m] (hm : 1<m) (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive) (T Δ t : ℝ) :
    short h χ ((rightFactor (ZMod.chineseRemainder h) χ)^2)
      (transverseRow (rightFactor (ZMod.chineseRemainder h) χ)) T Δ t=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t else 0 := by
  have H [NeZero (1*m)] (h' : (4:ℕ).Coprime (1*m))
      (χ' : DirichletCharacter ℂ (4*(1*m))) (hp : χ'.IsPrimitive) :
      (∑ r : Fin 3,∑' p,AllCuspAFEAtomDensity.shortTerm χ'
        (FourInducingLift.lift ((rightFactor (ZMod.chineseRemainder h') χ')^2))
        (BoundaryAtomTensor.value h' (FourBoundaryBasisCore.row r)
          (transverseRow (rightFactor (ZMod.chineseRemainder h') χ')))
        (FourBoundaryBasisCore.mass r*((m:ℝ)*Nat.totient (1*m))) T Δ p t)=
        if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ' t else 0 := by
    have H' := FourSelectedChannelDensity.transverse_short (Nat.coprime_one_left m) hm h' χ' hp T Δ t
    dsimp only at H'
    rw [←OddCompositeBoundaryAtoms.mixed_original _ hm,mixed_left_one,
      DistinguishedBoundaryChannelDensity.transverse_psi] at H'
    exact H'
  generalize hN : 1*m=N at H
  rw [Nat.one_mul] at hN
  subst N
  unfold short
  rw [transverse_mass]
  exact H h χ hχ

lemma axis_short {m : ℕ} [NeZero m] (h : (4:ℕ).Coprime m)
    (χ : DirichletCharacter ℂ (4*m)) (hχ : χ.IsPrimitive)
    (hsq : (((rightFactor (ZMod.chineseRemainder h) χ)⁻¹)^2).IsPrimitive) (T Δ t : ℝ) :
    short h χ (((rightFactor (ZMod.chineseRemainder h) χ)⁻¹)^2)
      (axisRow (rightFactor (ZMod.chineseRemainder h) χ)) T Δ t=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0 := by
  unfold short
  rw [axis_mass]
  exact FourSelectedChannelDensity.axis_short h χ hχ hsq T Δ t

lemma mixed_short {a b : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) (hb : 1<b)
    (h : (4:ℕ).Coprime (a*b)) (χ : DirichletCharacter ℂ (4*(a*b))) (hχ : χ.IsPrimitive)
    (ha : ((rightFactor (ZMod.chineseRemainder h) χ)^2).conductor=a) (T Δ t : ℝ) :
    short h χ (((rightFactor (ZMod.chineseRemainder h) χ)⁻¹)^2)
      (mixedRow hab (rightFactor (ZMod.chineseRemainder h) χ)) T Δ t=
      if 0<t then 2*(2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t) else 0 := by
  unfold short
  rw [mixed_mass,OddCompositeBoundaryAtoms.mixed_original hab hb,
    ←ConductorSelectedChannel.scalar_character hab _ ha]
  exact FourSelectedChannelDensity.conductor_short hab hb h χ hχ ha T Δ t

end DirichletWeylBound.FourSelectedRowDensity
