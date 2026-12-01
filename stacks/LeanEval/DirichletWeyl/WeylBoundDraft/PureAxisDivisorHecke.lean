module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAxisUnramified
public import LeanEval.DirichletWeyl.WeylBoundDraft.PureAxisInducing
public import LeanEval.DirichletWeyl.WeylBoundDraft.TwistedDivisorConvolution
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinDivisorConvolution

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PureAxisDivisorHecke
open Complex AxisTwistCharacters BoundaryPartialFourierDecomposition
open scoped ComplexConjugate

/-- The original multiplier turns the pure-axis signed negative mode into the actual inverse-pair
convolution, including all nonunit modes and modulus one. -/
theorem signed_negative {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (n : ℕ) (hn : n≠0) :
    χ⁻¹ (n : ZMod q)*BoundaryDivisorCoefficient.value q (axis (character χ)) s
      (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn)) =
      (2*BoundaryAxisUnramified.normalization (character χ) s) *
        CharacterDivisorConvolution.positive χ χ⁻¹ s n := by
  have H := BoundaryAxisUnramified.twisted_negative χ (character χ) s (n:ℤ) (by exact_mod_cast hn)
  have hc (z : ZMod q) : conj (χ z)=χ⁻¹ z := MulChar.star_apply' χ z
  have h1 : (1 : DirichletCharacter ℂ 1) (-1)=1 := by
    rw [Subsingleton.elim (-1 : ZMod 1) 1,map_one]
  simp only [Int.cast_natCast,hc] at H
  rw [H,SignedCharacterDivisorConvolution.value_neg_nat _ _ s n hn,parity,h1]
  simp only [one_mul,one_add_one_eq_two]
  calc
    _ = (2*BoundaryAxisUnramified.normalization (character χ) s) *
      (χ⁻¹ (n : ZMod q)*CharacterDivisorConvolution.positive
        (character χ)⁻¹ (1 : DirichletCharacter ℂ 1) s n) := by ring
    _ = _ := by
      rw [TwistedDivisorConvolution.positive (dvd_refl q) (one_dvd q),
        DirichletCharacter.changeLevel_self,map_one,mul_one,quotient]

/-- The conjugate critical parameter yields the original +t Hecke coefficient. -/
theorem critical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (n : ℕ) (hn : n≠0) :
    (n:ℂ)^(-I*(t:ℂ))*(χ⁻¹ (n : ZMod q)*BoundaryDivisorCoefficient.value q
      (axis (character χ)) (1/2-I*(t:ℂ)) (-(n:ℤ))
        (neg_ne_zero.mpr (by exact_mod_cast hn))) =
      (2*BoundaryAxisUnramified.normalization (character χ) (1/2-I*(t:ℂ))) *
        EisensteinHecke.coefficient q χ t n := by
  rw [signed_negative χ _ n hn,EisensteinDivisorConvolution.coefficient]
  ring

/-- Both physical signs agree after the original character multiplier. -/
theorem signs {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (n : ℤ) (hn : n≠0) :
    conj (χ (n : ZMod q))*BoundaryDivisorCoefficient.value q (axis (character χ)) s n hn =
    conj (χ (n : ZMod q))*BoundaryDivisorCoefficient.value q (axis (character χ)) s (-n) (neg_ne_zero.mpr hn) := by
  rw [BoundaryAxisUnramified.twisted_value χ (character χ) s n hn,
    BoundaryAxisUnramified.twisted_negative χ (character χ) s n hn,
    SignedCharacterDivisorConvolution.value_neg _ _ s n hn,parity,one_mul]

end DirichletWeylBound.PureAxisDivisorHecke
