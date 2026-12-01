module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.MixedModelDefs
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

set_option maxSynthPendingDepth 3

/-!
# Poisson summation in the `A`-variable

`A_poisson`: for `A ∈ R/(4N) + 2Nℤ`, the Gaussian sum `Σ_a e(σ A² − L A)` is `Σ_m` of a dual Gaussian
(Mathlib's `jacobiTheta₂_functional_equation` with `τ₀ = 8N²σ`, `z₀ = Rσ − 2NL`).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open Complex
open scoped Real

/-- Poisson summation for the `A`-sum. -/
theorem A_poisson (N : ℕ) [NeZero N] (R : ℤ) (σ L : ℂ) :
    ∑' a : ℤ, cexp (2 * π * I * σ * ((R : ℂ) / (4 * N) + 2 * N * a) ^ 2 -
        2 * π * I * L * ((R : ℂ) / (4 * N) + 2 * N * a)) =
      cexp (2 * π * I * ((R : ℂ) ^ 2 * σ / (16 * N ^ 2) - L * R / (4 * N))) *
        (1 / (-I * (8 * (N : ℂ) ^ 2 * σ)) ^ (1 / 2 : ℂ) *
          cexp (-π * I * ((R : ℂ) * σ - 2 * N * L) ^ 2 / (8 * (N : ℂ) ^ 2 * σ))) *
        ∑' m : ℤ, jacobiTheta₂_term m (((R : ℂ) * σ - 2 * N * L) / (8 * (N : ℂ) ^ 2 * σ))
          (-1 / (8 * (N : ℂ) ^ 2 * σ)) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set τ0 : ℂ := 8 * (N : ℂ) ^ 2 * σ with hτ0
  set z0 : ℂ := (R : ℂ) * σ - 2 * N * L with hz0
  set c0 : ℂ := 2 * π * I * ((R : ℂ) ^ 2 * σ / (16 * N ^ 2) - L * R / (4 * N)) with hc0
  have h1 : ∀ a : ℤ, cexp (2 * π * I * σ * ((R : ℂ) / (4 * N) + 2 * N * a) ^ 2 -
        2 * π * I * L * ((R : ℂ) / (4 * N) + 2 * N * a)) = cexp c0 * jacobiTheta₂_term a z0 τ0 := by
    intro a
    rw [jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    simp only [hτ0, hz0, hc0]
    field_simp
    ring
  simp_rw [h1]
  rw [tsum_mul_left]
  have h2 := jacobiTheta₂_functional_equation z0 τ0
  unfold jacobiTheta₂ at h2
  rw [h2]
  ring

end DirichletWeylBound.POS.Unit.Xi
