module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFree
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

/-! Explicit analytic obligations. These are propositions, not asserted estimates. -/
namespace DirichletWeylBound

open Complex MeasureTheory

noncomputable def eisensteinWeight (u : ℝ) : ℝ := u ^ 2 / (1 + u ^ 2)

noncomputable def weightedSixth (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (u : ℝ) : ℝ :=
  eisensteinWeight u * ‖χ.LFunction (1 / 2 + I * u)‖ ^ 6

noncomputable def gaussianSixthMoment (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℝ :=
  ∫ u : ℝ, Real.exp (-(u - t) ^ 2) * weightedSixth q χ u

/-- The global continuous moment input, retaining the vanishing Eisenstein weight. -/
def WeightedGlobalMomentBound : Prop :=
  ∃ B : ℝ, 2 < B ∧ ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 ≤ A ∧
    ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, 1 ≤ T →
      (∫ u in -T..T, weightedSixth q χ u) ≤ A * (q : ℝ) ^ (1 + η) * T ^ B

/-- The high-height short moment input with independent loss and threshold parameters. -/
def WeightedShortMomentBound : Prop :=
  ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ →
    ∃ A : ℝ, 0 ≤ A ∧ ∃ K : ℝ, 1 ≤ K ∧
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → ∀ T : ℝ, K * (q : ℝ) ^ δ ≤ T →
        (∫ u in T..T+1, weightedSixth q χ u) ≤
          A * (q : ℝ) ^ (1 + η) * T ^ (1 + η)

/-- Uniform analytic extraction; no moment-to-pointwise inference is assumed implicitly. -/
def WeightedPointwiseExtraction : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ t : ℝ,
      ‖χ.LFunction (1 / 2 + I * t)‖ ^ 6 ≤
        C * ((q : ℝ) * (1 + |t|)) ^ ρ * (1 + gaussianSixthMoment q χ t)

/-- Gaussian assembly output sufficient for the endpoint, with a harmless added one. -/
def GaussianMomentBound : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ →
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q),
        χ.IsPrimitive → χ ≠ 1 → ∀ t : ℝ,
        Integrable (fun u : ℝ => Real.exp (-(u - t) ^ 2) * weightedSixth q χ u) ∧
        1 + gaussianSixthMoment q χ t ≤
          A * (q : ℝ) ^ (1 + η) * ((1 + |t|) ^ (1 + η) + (q : ℝ) ^ (δ * B))

/-- The separate classical modulus-one obligation. -/
def ZetaWeylBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ,
    ‖riemannZeta (1 / 2 + I * t)‖ ≤ C * (1 + |t|) ^ (1 / 6 + ε)

end DirichletWeylBound
