module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticProfileCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalWeightedShortAFEVector

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticWeightedShortAFEVector
open Complex MeasureTheory Set OriginalWeightedShortAFEVector
open scoped ComplexConjugate
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
  (hχ : χ^2=1) (j : ℕ) (hj : 1≤j) (x : ℝ) (hx : 0<x)

include hχ
/-- Actual NEWshort selected coefficient for every quadratic character, including modulus one. -/
lemma standard_ae (n : ℕ) (hn : 0<n) :
    QuadraticFrickeChannel.standardTransform χ (vector T Δ hΔ hT χ j hj x hx n hn) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (EisensteinCriticalDomain.criticalPoint t))*
        (conj (EisensteinHecke.coefficient q χ (-t) n)*AFEWeightedShortPacket.packet T Δ χ j x t) := by
  obtain ⟨C,hC,hb⟩ := global_bound T Δ hΔ hT χ j hj x hx
  have hi (t:ℝ) := integrable_real T Δ hΔ hT χ j hj x hx t
  simp only [seed_eq T Δ hΔ hT χ j hj x hx] at hi
  have H := QuadraticProfileCoefficients.standard_ae
    (profile T Δ hΔ hT χ j hj x hx) (profile T Δ hΔ hT χ j hj x hx).continuous
    (moment T Δ hΔ hT χ j hj x hx) hC hb (energy T Δ hΔ hT χ j hj x hx) χ hχ n hn hi
  simpa only [←seed_eq T Δ hΔ hT χ j hj x hx,vector,
    OriginalKLAFEWeightedShort.real_transform χ j hj x hx hΔ hT] using H

/-- The genuine weighted positive-frequency Poincare vector is orthogonal to constants. -/
lemma inner_one (n : ℕ) (hn : 0<n) :
    inner ℂ (QuadraticConstantVector.oneVector q) (vector T Δ hΔ hT χ j hj x hx n hn)=0 := by
  obtain ⟨C,hC,hb⟩ := global_bound T Δ hΔ hT χ j hj x hx
  exact QuadraticProfileCoefficients.inner_one
    (profile T Δ hΔ hT χ j hj x hx) (profile T Δ hΔ hT χ j hj x hx).continuous
    (moment T Δ hΔ hT χ j hj x hx) hC hb (energy T Δ hΔ hT χ j hj x hx) χ hχ n hn

lemma projection_zero (n : ℕ) (hn : 0<n) :
    QuadraticConstantProjection.projection q (vector T Δ hΔ hT χ j hj x hx n hn)=0 := by
  rw [QuadraticConstantProjection.projection,NormalizedConstantProjection.projection_apply,
    inner_one T Δ hΔ hT χ hχ j hj x hx n hn,zero_div,zero_smul]

end DirichletWeylBound.QuadraticWeightedShortAFEVector
