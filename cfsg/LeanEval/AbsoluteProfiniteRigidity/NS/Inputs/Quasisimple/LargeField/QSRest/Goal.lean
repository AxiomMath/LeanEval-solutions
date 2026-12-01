module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog

/-!
# The goal predicate `QSRGoal P` for a family `P` of catalogue indices

`QSRGoal P` says: large-field `AutCover` for every finite perfect `S` with `S/Z(S) ≃* d.Group`,
`d` a Lie-type index satisfying `P`.  Each leaf file of `QSRest/` proves or sorries one `QSRGoal`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.QSRest

open NikolovSegal.Quasisimple

universe u

/-- Large-field `AutCover` for all finite perfect `S` with `S/Z(S) ≃* d.Group`, `d` in family `P`. -/
@[expose] def QSRGoal.{v} (P : TauCeti.ValidLieTypeIndex → Prop) : Prop :=
  ∃ K M : ℕ, ∀ d : TauCeti.ValidLieTypeIndex, P d → K < d.fieldOrder →
    ∀ {S : Type v} [Group S] [Finite S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* d.Group) → AutCover S M

theorem QSRGoal.mono {P Q : TauCeti.ValidLieTypeIndex → Prop} (h : ∀ d, P d → Q d)
    (hQ : QSRGoal.{u} Q) : QSRGoal.{u} P := by
  obtain ⟨K, M, hQ⟩ := hQ
  exact ⟨K, M, fun d hd hK S _ _ hS e => hQ d (h d hd) hK hS e⟩

theorem QSRGoal.or {P Q : TauCeti.ValidLieTypeIndex → Prop} (hP : QSRGoal.{u} P)
    (hQ : QSRGoal.{u} Q) : QSRGoal.{u} (fun d => P d ∨ Q d) := by
  obtain ⟨K₁, M₁, h₁⟩ := hP
  obtain ⟨K₂, M₂, h₂⟩ := hQ
  refine ⟨max K₁ K₂, max M₁ M₂, fun d hd hK S _ _ hS e => ?_⟩
  rcases hd with hd | hd
  · exact AutCover.mono (le_max_left _ _)
      (h₁ d hd (lt_of_le_of_lt (le_max_left _ _) hK) hS e)
  · exact AutCover.mono (le_max_right _ _)
      (h₂ d hd (lt_of_le_of_lt (le_max_right _ _) hK) hS e)

/-- A family whose members all have `fieldOrder ≤ c` is trivially a goal. -/
theorem QSRGoal.of_bounded {P : TauCeti.ValidLieTypeIndex → Prop} (c : ℕ)
    (h : ∀ d, P d → d.fieldOrder ≤ c) : QSRGoal.{u} P :=
  ⟨c, 0, fun d hd hK => absurd (h d hd) (not_le.2 hK)⟩

end NikolovSegal.Quasisimple.LargeField.QSRest
