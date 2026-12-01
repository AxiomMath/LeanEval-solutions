module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.StrongCompleteBaire

@[expose] public section

/-!
# Closed power subgroups and finite-quotient index bounds

Uniform power width is used in the standard compactness argument only to
show that the algebraic power subgroup is closed.  This file factors that
step out: closedness together with the uniform index bound in continuous
finite quotients already makes the power subgroup open.
-/

open AbsoluteProfiniteRigidity

universe u

namespace Submission.StrongCompleteAttempt

noncomputable section

/-- Every nonzero algebraic power subgroup is closed. -/
def HasClosedPowerSubgroups (P : ProfiniteGrp.{u}) : Prop :=
  ∀ n : ℕ, n ≠ 0 → IsClosed (powerSubgroup P n : Set P)

/-- The finite continuous quotients have a uniform index bound for each
fixed nonzero power word. -/
def HasUniformFiniteQuotientPowerIndexBounds
    (P : ProfiniteGrp.{u}) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ bound : ℕ,
    HasUniformFiniteQuotientPowerIndexBound P n bound

/-- Closedness replaces bounded width in the maximal-index stabilization
argument for a single power subgroup. -/
theorem isOpen_powerSubgroup_of_isClosed_of_uniformFiniteQuotientPowerIndexBound
    (P : ProfiniteGrp.{u}) (n bound : ℕ)
    (hclosed : IsClosed (powerSubgroup P n : Set P))
    (hbound : HasUniformFiniteQuotientPowerIndexBound P n bound) :
    IsOpen (powerSubgroup P n : Set P) := by
  classical
  obtain ⟨N₀, hmax⟩ :=
    exists_maximalIndex_finiteQuotientPowerPreimage P n bound hbound
  have hpower_le : powerSubgroup P n ≤
      finiteQuotientPowerPreimage P n N₀ :=
    powerSubgroup_le_finiteQuotientPowerPreimage P n N₀
  have hpreimage_le : finiteQuotientPowerPreimage P n N₀ ≤
      powerSubgroup P n := by
    intro x hx
    apply mem_powerSubgroup_of_mem_finiteQuotientPowerPreimages P n hclosed
    intro N
    let R : OpenNormalSubgroup P := N₀ ⊓ N
    have hR_le_N₀ : finiteQuotientPowerPreimage P n R ≤
        finiteQuotientPowerPreimage P n N₀ := by
      dsimp only [R]
      exact finiteQuotientPowerPreimage_inf_le_left P n N₀ N
    have hR_le_N : finiteQuotientPowerPreimage P n R ≤
        finiteQuotientPowerPreimage P n N := by
      dsimp only [R]
      exact finiteQuotientPowerPreimage_inf_le_right P n N₀ N
    letI : (finiteQuotientPowerPreimage P n R).FiniteIndex :=
      finiteIndex_finiteQuotientPowerPreimage P n R
    have hR_eq : finiteQuotientPowerPreimage P n R =
        finiteQuotientPowerPreimage P n N₀ := by
      apply le_antisymm hR_le_N₀
      by_contra hnot
      have hstrict : finiteQuotientPowerPreimage P n R <
          finiteQuotientPowerPreimage P n N₀ :=
        lt_of_le_of_ne hR_le_N₀ (by
          intro heq
          apply hnot
          rw [heq])
      have hindexStrict := Subgroup.index_strictAnti hstrict
      exact (Nat.not_lt_of_ge (hmax R)) hindexStrict
    apply hR_le_N
    rw [hR_eq]
    exact hx
  have heq : powerSubgroup P n =
      finiteQuotientPowerPreimage P n N₀ :=
    le_antisymm hpower_le hpreimage_le
  rw [heq]
  exact isOpen_finiteQuotientPowerPreimage P n N₀

/-- Closed algebraic power subgroups plus the uniform finite-quotient index
bounds imply open power subgroups. -/
theorem hasOpenPowerSubgroups_of_closed_of_uniformFiniteQuotientPowerIndexBounds
    (P : ProfiniteGrp.{u})
    (hclosed : HasClosedPowerSubgroups P)
    (hbound : HasUniformFiniteQuotientPowerIndexBounds P) :
    HasOpenPowerSubgroups P := by
  intro n hn
  obtain ⟨bound, hboundn⟩ := hbound n hn
  exact
    isOpen_powerSubgroup_of_isClosed_of_uniformFiniteQuotientPowerIndexBound
      P n bound (hclosed n hn) hboundn

/-- The corresponding strong-completeness endpoint. -/
theorem stronglyComplete_of_closedPowerSubgroups_of_uniformFiniteQuotientPowerIndexBounds
    (P : ProfiniteGrp.{u})
    (hclosed : HasClosedPowerSubgroups P)
    (hbound : HasUniformFiniteQuotientPowerIndexBounds P) :
    StronglyComplete P :=
  stronglyComplete_of_hasOpenPowerSubgroups P
    (hasOpenPowerSubgroups_of_closed_of_uniformFiniteQuotientPowerIndexBounds
      P hclosed hbound)

end

end Submission.StrongCompleteAttempt
