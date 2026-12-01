module

public import LeanEval.Ore.Lie.ExcResidue.WeylConjSign

/-!
# E6: the Weyl element of the highest root `β = (1,2,2,3,2,1)`: finite checks

`ṅ_β = U s_5 U⁻¹` with `U = n_{u}`, `u = [1,3,2,0,4,3,1,2,3,4]` (0-indexed simple roots).  It fixes
every root orthogonal to `β` (in particular all roots of the `A5` Levi, `α₂`-coordinate `0`) with
scalar `+1`, and sends every root with `α₂`-coordinate `≥ 1` to one with `α₂`-coordinate `≤ -1`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.E6Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcResidue

/-- the word `u` with `s_β = u s_5 u⁻¹` -/
@[expose] def uE6 : List (Fin Tag.E6.rank) :=
  [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨4, by decide⟩, ⟨3, by decide⟩,
    ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩]

/-- the simple reflection `s_5` -/
@[expose] def iE6 : Fin Tag.E6.rank := ⟨5, by decide⟩

/-- `α' = u⁻¹ α` -/
@[expose] def preE6 (α : Fin Tag.E6.rank → ℤ) : Fin Tag.E6.rank → ℤ :=
  wordImage Tag.E6 uE6.reverse α

/-- the image of `α` under `ṅ_β` -/
@[expose] def imgE6 (α : Fin Tag.E6.rank → ℤ) : Fin Tag.E6.rank → ℤ :=
  wordImage Tag.E6 uE6 (reflect Tag.E6 iE6 (preE6 α))

theorem levi_fixed_E6 : ∀ α ∈ rootFinset Tag.E6, α ⟨1, by decide⟩ = 0 →
    wordImage Tag.E6 uE6 (preE6 α) = α ∧ imgE6 α = α ∧
      wordSign Tag.E6 uE6 (preE6 α) * wordSign Tag.E6 uE6 (preE6 α) = 1 ∧
      reflSgn Tag.E6 uE6 iE6 (preE6 α) = 1 := by
  decide +kernel

theorem rad_swap_E6 : ∀ α ∈ rootFinset Tag.E6, 1 ≤ α ⟨1, by decide⟩ →
    wordImage Tag.E6 uE6 (preE6 α) = α ∧ imgE6 α ⟨1, by decide⟩ = - α ⟨1, by decide⟩ ∧
      wordSign Tag.E6 uE6 (preE6 α) * wordSign Tag.E6 uE6 (preE6 α) = 1 := by
  decide +kernel

/-- roots with `α₂`-coordinate `≥ 1` have positive height -/
theorem pos_height_E6 : ∀ α ∈ rootFinset Tag.E6, 1 ≤ α ⟨1, by decide⟩ → 0 < height α := by
  decide +kernel

/-- positive roots have non-negative `α₂`-coordinate -/
theorem nonneg_E6 : ∀ α ∈ rootFinset Tag.E6, 0 < height α → 0 ≤ α ⟨1, by decide⟩ := by
  decide +kernel

/-- `imgE6` is a root whenever `α` is one (reflections) -/
theorem isRoot_imgE6 {α : Fin Tag.E6.rank → ℤ} (hα : IsRoot Tag.E6 α) : IsRoot Tag.E6 (imgE6 α) := by
  unfold imgE6 preE6
  exact isRoot_wordImage _ (IsRoot.reflect _ (isRoot_wordImage _ hα))

end CFSG.LeanEval.Ore.ExcResidue.E6Three
