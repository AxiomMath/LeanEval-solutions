module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticProfileCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalWeightedAFEVector

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticWeightedAFEVector
open Complex MeasureTheory Set OriginalWeightedAFEVector
open scoped ComplexConjugate
variable (T : ℝ) (hT : 0<T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
  (hχ : χ^2=1) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x)

include hχ
/-- Actual LOWweighted selected coefficient for every quadratic character, including modulus one. -/
lemma standard_ae (n : ℕ) (hn : 0<n) :
    QuadraticFrickeChannel.standardTransform χ (vector T hT χ j hj x hx n hn) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
        (conj (EisensteinHecke.coefficient q χ (-t) n)*AFEWeightedLowPacket.packet T χ j x t) := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ j hj x hx
  have hi (t:ℝ) := integrable_real T hT χ j hj x hx t
  simp only [OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx] at hi
  have H := QuadraticProfileCoefficients.standard_ae
    (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx)
    (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx).continuous
    (moment T hT χ j hj x hx) hC hb (energy T hT χ j hj x hx) χ hχ n hn hi
  simpa only [←OriginalKLAFEWeightedLow.seed_eq T hT χ j hj x hx,vector,
    OriginalKLAFEWeightedLow.transform T hT χ j hj x hx] using H

/-- Genuine orthogonality of each actual weighted positive-frequency Poincare vector to constants. -/
lemma inner_one (n : ℕ) (hn : 0<n) :
    inner ℂ (QuadraticConstantVector.oneVector q) (vector T hT χ j hj x hx n hn)=0 := by
  obtain ⟨C,hC,hb⟩ := AFEWeightedLowSeedExponential.global_bound T hT χ j hj x hx
  exact QuadraticProfileCoefficients.inner_one
    (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx)
    (OriginalKLAFEWeightedLow.profile T hT χ j hj x hx).continuous
    (moment T hT χ j hj x hx) hC hb (energy T hT χ j hj x hx) χ hχ n hn

lemma projection_zero (n : ℕ) (hn : 0<n) :
    QuadraticConstantProjection.projection q (vector T hT χ j hj x hx n hn)=0 := by
  rw [QuadraticConstantProjection.projection,NormalizedConstantProjection.projection_apply,
    inner_one T hT χ hχ j hj x hx n hn,zero_div,zero_smul]

end DirichletWeylBound.QuadraticWeightedAFEVector
