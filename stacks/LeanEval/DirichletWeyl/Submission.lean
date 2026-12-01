import LeanEval.DirichletWeyl.ChallengeDeps
import LeanEval.DirichletWeyl.Helpers
import LeanEval.DirichletWeyl.WeylBoundDraft.Main

open DirichletWeylBound
open Complex

set_option autoImplicit false

namespace Submission

theorem corollary_1_3 (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ,
    ∀ q (_hq : q.IsCubeFree) [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ.IsPrimitive) (t : ℝ),
      ‖χ.LFunction (1 / 2 + I * t)‖ ≤ C * q ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε) := by
  obtain ⟨C, hC⟩ := weyl_bound_cube_free ε hε
  exact ⟨C, fun q hq _ χ hχ t => hC q hq χ hχ t⟩

end Submission
