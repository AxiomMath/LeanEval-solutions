module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFree

set_option maxSynthPendingDepth 3

@[expose] public section

/-! Precise intermediate hypotheses for analytic extraction, asserted nowhere here. -/
namespace DirichletWeylBound

open Complex

/-- A uniform reflection estimate with an exponent proportional to the strip displacement. -/
def LFunctionReflectionBound : Prop :=
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x u : ℝ, 0 ≤ x → x ≤ 1 / 4 →
      ‖χ.LFunction ((1 / 2 - x : ℝ) + I * u)‖ ≤
        C * ((q : ℝ) * (1 + |u|)) ^ (D * x) *
          ‖χ.LFunction ((1 / 2 + x : ℝ) + I * u)‖

/-- Fixed-character vertical growth; no uniformity in the conductor is required. -/
def LFunctionVerticalGrowth : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ s : ℂ, (1 / 4 : ℝ) ≤ s.re → s.re ≤ 7 / 4 →
      ‖χ.LFunction s‖ ≤ A * Real.exp (B * |s.im|)

end DirichletWeylBound
