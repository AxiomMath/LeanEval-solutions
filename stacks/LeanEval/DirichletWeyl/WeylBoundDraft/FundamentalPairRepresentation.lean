module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SecondOrderWronskian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import LeanEval.DirichletWeyl.WeylBoundDraft.SecondOrderUniqueness

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.FundamentalPairRepresentation
open Set SecondOrderWronskian

/-- An actual normalized fundamental pair spans all classical solutions on its full half-line. -/
theorem represent {Y : ℝ} {V u u₁ k k₁ g g₁ : ℝ → ℂ}
    (hV : ContinuousOn V (Ioi Y))
    (hu : ∀ x > Y, HasDerivAt u (u₁ x) x)
    (hu₁ : ∀ x > Y, HasDerivAt u₁ (V x * u x) x)
    (hk : ∀ x > Y, HasDerivAt k (k₁ x) x)
    (hk₁ : ∀ x > Y, HasDerivAt k₁ (V x * k x) x)
    (hg : ∀ x > Y, HasDerivAt g (g₁ x) x)
    (hg₁ : ∀ x > Y, HasDerivAt g₁ (V x * g x) x)
    {b : ℝ} (hb : Y < b) (hw : wronskian g g₁ k k₁ b = 1) :
    ∃ A B : ℂ, ∀ y > Y, u y = A*k y+B*g y ∧ u₁ y = A*k₁ y+B*g₁ y := by
  let A := u b*g₁ b-u₁ b*g b
  let B := u₁ b*k b-u b*k₁ b
  have hv (x : ℝ) (hx : Y < x) :
      HasDerivAt (fun t => A*k t+B*g t) (A*k₁ x+B*g₁ x) x := by
    simpa only [Pi.add_def] using ((hk x hx).const_mul A).add ((hg x hx).const_mul B)
  have hv₁ (x : ℝ) (hx : Y < x) :
      HasDerivAt (fun t => A*k₁ t+B*g₁ t) (V x*(A*k x+B*g x)) x := by
    exact (((hk₁ x hx).const_mul A).add ((hg₁ x hx).const_mul B)).congr_deriv (by ring)
  have h0 : u b = A*k b+B*g b := by
    symm
    calc
      A*k b+B*g b = u b * wronskian g g₁ k k₁ b := by dsimp [A,B,wronskian]; ring
      _ = u b := by rw [hw,mul_one]
  have h1 : u₁ b = A*k₁ b+B*g₁ b := by
    symm
    calc
      A*k₁ b+B*g₁ b = u₁ b * wronskian g g₁ k k₁ b := by dsimp [A,B,wronskian]; ring
      _ = u₁ b := by rw [hw,mul_one]
  exact ⟨A,B,SecondOrderUniqueness.eq hV hu hu₁ hv hv₁ hb h0 h1⟩

end DirichletWeylBound.FundamentalPairRepresentation
