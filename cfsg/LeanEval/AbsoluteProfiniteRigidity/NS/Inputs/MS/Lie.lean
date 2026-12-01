module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Reduction
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Mann–Shalev growth: Lie-type socles (deep leaves)

Target (`t`-form, weaker than the Liebeck–Shalev log-form, which implies it via
`classBoundT_of_classBoundLog`): the maximal supplements of index `t` of the socle `S` in an
almost simple `A` lie in `≤ t ^ C₀` conjugacy classes.  See `BLUEPRINT-MSLie.md`.
-/

@[expose] public section

namespace NikolovSegal.MS

open TauCeti

universe u

/-- Classical families `A, ²A, B, C, D, ²D` of the catalogue. -/
def LieClassical (d : ValidLieTypeIndex) : Prop :=
  match d.1 with
  | .A _ _ | .twistedA _ _ | .B _ _ | .C _ _ | .D _ _ | .twistedD _ _ => True
  | _ => False

/-- Exceptional families of the catalogue: `E₆, E₇, E₈, F₄, G₂, ²E₆, ³D₄`. -/
def LieExceptional (d : ValidLieTypeIndex) : Prop :=
  match d.1 with
  | .E6 _ | .E7 _ | .E8 _ | .F4 _ | .G2 _ | .twistedE6 _ | .trialityD4 _ => True
  | _ => False

/-- Suzuki, Ree and Tits groups (rank one / twisted rank two). -/
def LieSuzukiRee (d : ValidLieTypeIndex) : Prop :=
  match d.1 with
  | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => True
  | _ => False

theorem lie_cases (d : ValidLieTypeIndex) :
    LieClassical d ∨ LieExceptional d ∨ LieSuzukiRee d := by
  obtain ⟨d, hv⟩ := d
  cases d <;> simp [LieClassical, LieExceptional, LieSuzukiRee]

end NikolovSegal.MS
