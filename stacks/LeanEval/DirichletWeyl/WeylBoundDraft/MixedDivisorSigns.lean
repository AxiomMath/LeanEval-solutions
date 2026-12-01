module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedDivisorHecke

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.MixedDivisorSigns
open Complex MixedInducingPair
open scoped ComplexConjugate

/-- After the actual character multiplier, both physical Fourier signs of the square-character
mixed atom agree; this includes every ramified mode. -/
theorem equal {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) (s : ℂ) (n : ℤ) (hn : n≠0) :
    conj (χ (n : ZMod (a*b))) * BoundaryDivisorCoefficient.value (a*b)
      (MixedDivisorHecke.row h χ) s n hn =
    conj (χ (n : ZMod (a*b))) * BoundaryDivisorCoefficient.value (a*b)
      (MixedDivisorHecke.row h χ) s (-n) (neg_ne_zero.mpr hn) := by
  unfold MixedDivisorHecke.row
  rw [BoundaryMixedUnramified.twisted_value h hb χ (axisCharacter h χ) (transverseCharacter h χ) s n hn,
    BoundaryMixedUnramified.twisted_negative_value h hb χ (axisCharacter h χ) (transverseCharacter h χ) s n hn]
  change conj (χ (n : ZMod (a*b))) *
      (BoundaryMixedLSeries.normalization (axisCharacter h χ) (transverseCharacter h χ) s *
        SignedCharacterDivisorConvolution.value (axisCharacter h χ)⁻¹
          (transverseCharacter h χ)⁻¹ s n hn) =
    conj (χ (n : ZMod (a*b))) *
      (BoundaryMixedLSeries.normalization (axisCharacter h χ) (transverseCharacter h χ) s *
        SignedCharacterDivisorConvolution.value (axisCharacter h χ)⁻¹
          (transverseCharacter h χ)⁻¹ s (-n) (neg_ne_zero.mpr hn))
  rw [SignedCharacterDivisorConvolution.value_neg _ _ s n hn,(parity h χ).1,one_mul]

end DirichletWeylBound.MixedDivisorSigns
