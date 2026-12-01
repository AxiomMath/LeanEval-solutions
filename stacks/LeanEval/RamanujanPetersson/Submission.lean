import LeanEval.RamanujanPetersson.ChallengeDeps
import LeanEval.RamanujanPetersson.Helpers
import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Assembly.Main

open LeanEval.NumberTheory.RamanujanTauProblem
open ModularForm UpperHalfPlane

namespace Submission

theorem ramanujan_petersson :
    ∀ p : ℕ, Prime p → ‖τ p‖ ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  intro p hp
  exact RamanujanPetersson.norm_tau_le p hp

end Submission
