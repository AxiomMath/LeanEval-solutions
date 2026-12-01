module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFree
public import Mathlib.Tactic.Positivity

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound

open Complex

theorem modulus_eq_one_of_primitive_principal {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hprincipal : χ = 1) : q = 1 := by
  have hc := (DirichletCharacter.isPrimitive_def χ).mp hχ
  rw [hprincipal, DirichletCharacter.conductor_one] at hc
  exact hc.symm

/-- The principal primitive branch of the benchmark is exactly the zeta branch. -/
theorem corollary_of_nonprincipal_and_zeta (ε : ℝ)
    (hNonprincipal : ∃ C : ℝ,
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q)
        (_hχ : χ.IsPrimitive) (_hχ1 : χ ≠ 1) (t : ℝ),
        ‖χ.LFunction (1 / 2 + I * t)‖ ≤
          C * (q : ℝ) ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε))
    (hZeta : ∃ C : ℝ, ∀ t : ℝ,
      ‖riemannZeta (1 / 2 + I * t)‖ ≤ C * (1 + |t|) ^ (1 / 6 + ε)) :
    ∃ C : ℝ,
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q)
        (_hχ : χ.IsPrimitive) (t : ℝ),
        ‖χ.LFunction (1 / 2 + I * t)‖ ≤
          C * (q : ℝ) ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε) := by
  obtain ⟨A, hA⟩ := hNonprincipal
  obtain ⟨B, hB⟩ := hZeta
  refine ⟨max A B, ?_⟩
  intro q hq inst χ hχ t
  by_cases hprincipal : χ = 1
  · have hq1 := modulus_eq_one_of_primitive_principal hχ hprincipal
    subst q
    simpa only [Nat.cast_one, Real.one_rpow, mul_one,
      DirichletCharacter.LFunction_modOne_eq] using
      (hB t).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (by positivity))
  · exact (hA q hq χ hχ hprincipal t).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left A B) (by positivity)) (by positivity))

end DirichletWeylBound
