module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleInduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedDivisorSigns
public import LeanEval.DirichletWeyl.WeylBoundDraft.PureAxisDivisorHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFixedScalarExpansion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OddAtomHeckeData
open Complex BoundaryFixedScalarExpansion BoundaryPartialFourierDecomposition
open scoped ComplexConjugate

/-- Genuine inducing and signed-arithmetic data for one actual odd boundary atom.
The scalar is independent of the Fourier mode, including the pure-axis m=1 endpoint. -/
def Data {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (K : ZMod m×ZMod m→ℂ) : Prop :=
  ∃ μ ν : DirichletCharacter ℂ m,μ*ν=χ^2 ∧ μ.conductor*ν.conductor∣m ∧ μ.Even ∧
    ∃ S : ℝ→ℂ,∀ (t : ℝ) (n : ℕ) (hn : 0<n),
      ((n:ℂ)^(-I*(t:ℂ))*(conj (χ (n:ZMod m))*
        BoundaryDivisorCoefficient.value m (fun c d=>K (c,d)) (1/2-I*(t:ℂ))
          (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')))=
        S t*EisensteinHecke.coefficient m (χ*μ⁻¹) t n) ∧
      (conj (χ (n:ZMod m))*BoundaryDivisorCoefficient.value m (fun c d=>K (c,d))
        (1/2-I*(t:ℂ)) (n:ℤ) (by exact_mod_cast hn.ne')=
        conj (χ (n:ZMod m))*BoundaryDivisorCoefficient.value m (fun c d=>K (c,d))
          (1/2-I*(t:ℂ)) (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')))

theorem axis {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    Data χ (fun cd=>BoundaryPartialFourierDecomposition.axis (AxisTwistCharacters.character χ) cd.1 cd.2) := by
  have hp := PureAxisInducing.data χ
  refine ⟨1,χ^2,hp.1,hp.2.2.1,hp.2.2.2.1,
    (fun t=>2*BoundaryAxisUnramified.normalization (AxisTwistCharacters.character χ) (1/2-I*(t:ℂ))),?_⟩
  intro t n hn
  have hc : conj (χ (n:ZMod m))=χ⁻¹ (n:ZMod m) := MulChar.star_apply' χ _
  constructor
  · simpa only [hc,inv_one,mul_one] using PureAxisDivisorHecke.critical χ t n hn.ne'
  · simpa only [Int.cast_natCast] using PureAxisDivisorHecke.signs χ (1/2-I*(t:ℂ))
      (n:ℤ) (by exact_mod_cast hn.ne')

theorem mixed {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) : Data χ (fun cd=>MixedDivisorHecke.row h χ cd.1 cd.2) := by
  refine ⟨MixedInducingPair.mu h χ,MixedInducingPair.nu h χ,MixedInducingPair.pair h χ,
    MixedInducingPair.level h χ,(MixedInducingPair.even h χ).1,
    (fun t=>2*BoundaryMixedLSeries.normalization (MixedInducingPair.axisCharacter h χ)
      (MixedInducingPair.transverseCharacter h χ) (1/2-I*(t:ℂ))),?_⟩
  intro t n hn
  have hc : conj (χ (n:ZMod (a*b)))=χ⁻¹ (n:ZMod (a*b)) := MulChar.star_apply' χ _
  constructor
  · simpa only [hc] using MixedDivisorHecke.critical_coefficient h hb χ t n hn.ne'
  · simpa only [Int.cast_natCast] using MixedDivisorSigns.equal h hb χ (1/2-I*(t:ℂ))
      (n:ℤ) (by exact_mod_cast hn.ne')

theorem atom {m : ℕ} [NeZero m] (ho : Odd m) (χ ψ : DirichletCharacter ℂ m)
    (K : ZMod m×ZMod m→ℂ) (hK : FixedAtom χ ψ K) : Data χ K :=
  BoundaryCompatibleInduction.of_form (fun _ _ χ _ K=>Data χ K)
    (fun _ _ χ=>axis χ) (fun _ _ _ _ h hb χ=>mixed h hb χ) χ ψ K
    (BoundaryCompatibleNormalForm.of_atom hK.1 ho) hK.2.1

end DirichletWeylBound.OddAtomHeckeData
