module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterDivisorConvolution
public import LeanEval.DirichletWeyl.WeylBoundDraft.DivisorConvolutionPower
public import LeanEval.DirichletWeyl.WeylBoundDraft.InducingPairAFE

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.EisensteinDivisorConvolution
open Complex CharacterDivisorConvolution

/-- The new divisor form is exactly the pre-existing two shifted-character convolution. -/
theorem shifted_pair {q : ℕ} (A B : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    LSeries.convolution (EisensteinHecke.shifted q A t) (EisensteinHecke.shifted q B (-t)) n =
      (n : ℂ)^(-I*(t : ℂ)) * positive A B (1/2-I*(t : ℂ)) n := by
  have he : -I*((-t : ℝ) : ℂ) - (-I*(t : ℂ)) = 1-2*(1/2-I*(t : ℂ)) := by
    push_cast
    ring
  unfold EisensteinHecke.shifted positive
  rw [DivisorConvolutionPower.common_power, he]

/-- Compatibility with the literal existing inverse-pair Eisenstein Hecke coefficient. -/
theorem coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    EisensteinHecke.coefficient q χ t n =
      (n : ℂ)^(-I*(t : ℂ)) * positive χ χ⁻¹ (1/2-I*(t : ℂ)) n :=
  shifted_pair χ χ⁻¹ t n

/-- The actual inducing-pair coefficient consumes this divisor convolution without replacement. -/
theorem inducing_pair {q : ℕ} (χ μ ν : DirichletCharacter ℂ q)
    (hpair : μ*ν = χ^2) (t : ℝ) (n : ℕ) :
    EisensteinHecke.coefficient q (χ*μ⁻¹) t n =
      (n : ℂ)^(-I*(t : ℂ)) * positive (χ*μ⁻¹) (χ*ν⁻¹) (1/2-I*(t : ℂ)) n := by
  rw [← InducingPairAFE.coefficient_eq χ μ ν hpair t]
  exact shifted_pair _ _ t n
/-- The literal pre-existing Hecke coefficient has the genuine absolute shifted-product series. -/
theorem coefficient_hasSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (z : ℂ) (hz : 1 < z.re) :
    LSeriesHasSum (EisensteinHecke.coefficient q χ t) z
      (χ.LFunction (z+I*(t : ℂ)) * χ⁻¹.LFunction (z-I*(t : ℂ))) := by
  let s : ℂ := 1/2-I*(t : ℂ)
  have he : z+I*(t : ℂ)+2*s-1 = z-I*(t : ℂ) := by dsimp [s]; ring
  have h := CharacterDivisorConvolution.hasSum χ χ⁻¹ s (z+I*(t : ℂ))
    (by simpa using hz) (by rw [he]; simpa using hz)
  rw [he] at h
  have hc : EisensteinHecke.coefficient q χ t =
      fun n => positive χ χ⁻¹ s n * (n : ℂ)^(-I*(t : ℂ)) := by
    funext n
    rw [coefficient]
    exact mul_comm _ _
  rw [hc]
  change HasSum _ _
  rw [show LSeries.term (fun n => positive χ χ⁻¹ s n * (n : ℂ)^(-I*(t : ℂ))) z =
      LSeries.term (positive χ χ⁻¹ s) (z-(-I*(t : ℂ))) from
        funext (term_mul_cpow _ _ _)]
  rw [show z-(-I*(t : ℂ)) = z+I*(t : ℂ) by ring]
  exact h
/-- The original inducing-pair character product is recovered in the genuine convergence region. -/
theorem inducing_pair_hasSum {q : ℕ} [NeZero q] (χ μ ν : DirichletCharacter ℂ q)
    (hpair : μ*ν = χ^2) (t : ℝ) (z : ℂ) (hz : 1 < z.re) :
    LSeriesHasSum (EisensteinHecke.coefficient q (χ*μ⁻¹) t) z
      ((χ*μ⁻¹).LFunction (z+I*(t : ℂ)) * (χ*ν⁻¹).LFunction (z-I*(t : ℂ))) := by
  rw [InducingCharacterPair.inverse_pair χ μ ν hpair]
  exact coefficient_hasSum _ t z hz
end DirichletWeylBound.EisensteinDivisorConvolution
