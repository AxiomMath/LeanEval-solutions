module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.A1
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.TwA
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.CB
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.B2
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.BOdd
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.D
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.TwD
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.E67
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.E8
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.FG
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.TwE6
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Tri
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Suz
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Ree
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Tits

/-!
# Quasisimple groups of Lie type over large fields: the families other than type `A_r`, `r ≥ 2`

Owned by the sub-lead `quasisimple`.  The theorem is assembled from one leaf per family in
`QSRest/*.lean` (each of the form `QSRGoal P`, see `QSRest/Goal.lean`); the generic descent from a
centrally closed perfect cover is in `QSRest/Generic.lean`.

| leaf | family | status |
|---|---|---|
| `A1` | `A₁` (`PSL₂`) | done |
| `TwA` | `²A_r` (`PSU`) | done |
| `CB` | `C_r` (`r ≥ 3`), `B_r` even `q` (`r ≥ 3`) | **done** (`QSTypeC`) |
| `B2` | `B₂ = C₂` | done |
| `BOdd` | `B_r`, `q` odd, `r ≥ 3` | done |
| `D`, `TwD` | `D_r`, `²D_r` | done |
| `E67` | `E₆`, `E₇` | done |
| `E8` | `E₈` | **done** |
| `FG` | `F₄`, `G₂` | **done** (modulo `AutForm/F4G2Even.lean`) |
| `TwE6`, `Tri`, `Suz`, `Ree` | `²E₆`, `³D₄`, `Sz`, `²G₂`, `²F₄` | done |
| `Tits` | `²F₄(2)'` | **done** (finite) |
-/

public section

namespace NikolovSegal.Quasisimple.LargeField

open QSRest

universe u

/-- Large-field `AutCover` for every finite quasisimple `S` with `S/Z(S)` the Lie-type group `d`,
for all `d` not of type `A_r` with `r ≥ 2` (those are in `QSTypeA.lean`). -/
theorem qs_lie_largeField_autCover_rest : ∃ K M : ℕ, ∀ (d : TauCeti.ValidLieTypeIndex),
    (¬ ∃ (r : ℕ) (q : TauCeti.PrimePower), d.1 = .A r q ∧ 2 ≤ r) → K < d.fieldOrder →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* d.Group) → AutCover S M := by
  have hall := qsr_leaf_A1.{u}.or (qsr_leaf_TwA.{u}.or (qsr_leaf_CB.{u}.or (qsr_leaf_B2.{u}.or
    (qsr_leaf_BOdd.{u}.or (qsr_leaf_D.{u}.or (qsr_leaf_TwD.{u}.or (qsr_leaf_E67.{u}.or
    (qsr_leaf_E8.{u}.or (qsr_leaf_FG.{u}.or (qsr_leaf_TwE6.{u}.or (qsr_leaf_Tri.{u}.or
    (qsr_leaf_Suz.{u}.or (qsr_leaf_Ree.{u}.or qsr_leaf_Tits.{u}))))))))))))) 
  refine QSRGoal.mono (P := fun d => ¬ ∃ (r : ℕ) (q : TauCeti.PrimePower), d.1 = .A r q ∧ 2 ≤ r)
    (fun d hd => ?_) hall
  obtain ⟨d, hv⟩ := d
  have hr := (TauCeti.LieTypeIndex.inStandardRange_iff _).1
    ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
  cases d with
  | A r q =>
    have : r = 1 := by
      have h1 := hr.1
      by_contra h
      exact hd ⟨r, q, rfl, by omega⟩
    subst this
    exact Or.inl ⟨q, rfl⟩
  | twistedA r q =>
    (iterate 1 right)
    left
    exact ⟨r, q, rfl⟩
  | B r q =>
    right
    by_cases h2 : q.p = 2 ∧ 3 ≤ r
    · right
      left
      exact ⟨r, q, Or.inr ⟨rfl, h2.1⟩, h2.2⟩
    · by_cases h3 : r = 2
      · subst h3
        (iterate 2 right)
        left
        exact ⟨q, rfl⟩
      · have : q.p ≠ 2 := fun hp => h2 ⟨hp, by have := hr.1; omega⟩
        (iterate 3 right)
        left
        exact ⟨r, q, rfl, this, by have := hr.1; omega⟩
  | C r q =>
    (iterate 2 right)
    left
    exact ⟨r, q, Or.inl rfl, hr.1⟩
  | D r q =>
    (iterate 5 right)
    left
    exact ⟨r, q, rfl⟩
  | twistedD r q =>
    (iterate 6 right)
    left
    exact ⟨r, q, rfl⟩
  | E6 q =>
    (iterate 7 right)
    left
    exact Or.inl ⟨q, rfl⟩
  | E7 q =>
    (iterate 7 right)
    left
    exact Or.inr ⟨q, rfl⟩
  | E8 q =>
    (iterate 8 right)
    left
    exact ⟨q, rfl⟩
  | F4 q =>
    (iterate 9 right)
    left
    exact Or.inl ⟨q, rfl⟩
  | G2 q =>
    (iterate 9 right)
    left
    exact Or.inr ⟨q, rfl⟩
  | twistedE6 q =>
    (iterate 10 right)
    left
    exact ⟨q, rfl⟩
  | trialityD4 q =>
    (iterate 11 right)
    left
    exact ⟨q, rfl⟩
  | suzuki m =>
    (iterate 12 right)
    left
    exact ⟨m, rfl⟩
  | reeG2 m =>
    (iterate 13 right)
    left
    exact Or.inl ⟨m, rfl⟩
  | reeF4 m =>
    (iterate 13 right)
    left
    exact Or.inr ⟨m, rfl⟩
  | tits =>
    (iterate 14 right)
    rfl

end NikolovSegal.Quasisimple.LargeField
