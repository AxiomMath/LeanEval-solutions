module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedLSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryMixedUnramified
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedInducingPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.TwistedDivisorConvolution
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinDivisorConvolution

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.MixedDivisorHecke
open Complex MixedInducingPair BoundaryPartialFourierDecomposition
open scoped ComplexConjugate

/-- The literal mixed atom with the inverse-square characters of the original global character. -/
def row {a b : ℕ} (h : a.Coprime b) (χ : DirichletCharacter ℂ (a*b))
    (c d : ZMod (a*b)) : ℂ :=
  BoundaryAtomTensor.value h
    (fun cd => axis (axisCharacter h χ) cd.1 cd.2)
    (fun cd => transverse (transverseCharacter h χ) cd.1 cd.2) (c,d)

/-- The original inverse-character multiplier converts the full signed negative-mode divisor sum
into the exact inducing convolution, including all nonunit modes. -/
theorem signed_negative {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b))
    (s : ℂ) (n : ℕ) (hn : n≠0) :
    χ⁻¹ (n : ZMod (a*b)) * BoundaryDivisorCoefficient.value (a*b) (row h χ) s
      (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn)) =
      (2*BoundaryMixedLSeries.normalization (axisCharacter h χ) (transverseCharacter h χ) s) *
        CharacterDivisorConvolution.positive (χ*(mu h χ)⁻¹) (χ*(nu h χ)⁻¹) s n := by
  unfold row
  have H := BoundaryMixedUnramified.twisted_negative_value h hb χ
    (axisCharacter h χ) (transverseCharacter h χ) s (n:ℤ) (by exact_mod_cast hn)
  have hc (x : ZMod (a*b)) : conj (χ x) = χ⁻¹ x := MulChar.star_apply' χ x
  simp only [Int.cast_natCast,hc] at H
  rw [H]
  change χ⁻¹ (n : ZMod (a*b)) *
    (BoundaryMixedLSeries.normalization (axisCharacter h χ) (transverseCharacter h χ) s *
      SignedCharacterDivisorConvolution.value (axisCharacter h χ)⁻¹
        (transverseCharacter h χ)⁻¹ s (-(n:ℤ)) _) = _
  rw [SignedCharacterDivisorConvolution.value_neg_nat _ _ _ n hn,
    (parity h χ).1,(parity h χ).2]
  simp only [one_mul,one_add_one_eq_two]
  calc
    _ = (2*BoundaryMixedLSeries.normalization (axisCharacter h χ) (transverseCharacter h χ) s) *
        (χ⁻¹ (n : ZMod (a*b)) * CharacterDivisorConvolution.positive
          (axisCharacter h χ)⁻¹ (transverseCharacter h χ)⁻¹ s n) := by ring
    _ = _ := by
      rw [TwistedDivisorConvolution.positive (a.dvd_mul_right b) (b.dvd_mul_left a),
        quotient_twist,divisor_twist]

/-- At the conjugate critical parameter, the literal mode power yields the original Hecke
coefficient at +t, with a scalar independent of the positive mode. -/
theorem critical_coefficient {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b))
    (t : ℝ) (n : ℕ) (hn : n≠0) :
    (n:ℂ)^(-I*(t:ℂ)) * (χ⁻¹ (n : ZMod (a*b)) *
      BoundaryDivisorCoefficient.value (a*b) (row h χ) (1/2-I*(t:ℂ))
        (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn))) =
      (2*BoundaryMixedLSeries.normalization (axisCharacter h χ) (transverseCharacter h χ)
        (1/2-I*(t:ℂ))) * EisensteinHecke.coefficient (a*b) (χ*(mu h χ)⁻¹) t n := by
  rw [signed_negative h hb χ _ n hn,
    EisensteinDivisorConvolution.inducing_pair χ _ _ (pair h χ)]
  ring

end DirichletWeylBound.MixedDivisorHecke
