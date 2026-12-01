module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.One2

/-!
# `m = 1`: the final assembly
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix TauCeti QuadraticMap CFSG.ClassicalGroups.Orthogonal CFSG.ClassicalInvolution
open CFSG.LeanEval.Ore.OmegaMinus.Base
open scoped commutatorElement

namespace BlockData

variable {m : ℕ} {K : Type} [Field K] {b c : K} (D : BlockData m K b c)

theorem map_iso_le' : (Iso m K b c).map (Units.map D.B) ≤ Iso (m + 1) K b c := by
  rw [Subgroup.map_le_iff_le_comap]
  refine Subgroup.closure_le _ |>.2 fun A hA => ?_
  refine Subgroup.subset_closure ?_
  intro v
  exact D.Q_B _ hA v

theorem map_omega {M : Matrix.GeneralLinearGroup (Idx m) K} (hM : M ∈ OmegaM m K b c) :
    Units.map D.B M ∈ OmegaM (m + 1) K b c := by
  have hle : (⁅Iso m K b c, Iso m K b c⁆).map (Units.map D.B) ≤ ⁅Iso (m + 1) K b c, Iso (m + 1) K b c⁆ := by
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono D.map_iso_le' D.map_iso_le'
  exact hle ⟨M, hM, rfl⟩

end BlockData

end CFSG.LeanEval.Ore.OmegaMinus
