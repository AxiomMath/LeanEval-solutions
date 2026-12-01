module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Inner
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Catalog
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# T1: the class number bound for groups of Lie type

Blueprint node: T1 (`BLUEPRINT.md`, section "NS and the T1 overlay"), node `Lie`.

Reference: Liebeck–Shalev, Invent. Math. 159 (2005), class number bounds; Landazuri–Seitz, J. Algebra 32 (1974); Fulman–Guralnick, *Bounds on the number and sizes of conjugacy classes in finite Chevalley groups* (2012).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

/-- **Class number versus minimal degree for groups of Lie type**: there are `C, s` with
`k(S) ≤ C·m^s` for some `m` such that `S` is `m`-quasirandom, for every quasisimple `S` of Lie
type.  Proved from the weak Landazuri–Seitz bound and the class number bound
(`Outer/ClassNumberBound.lean`). -/
@[expose] def LieClassNumberBound : Prop :=
  ∃ C s : ℕ, ∀ d : TauCeti.ValidLieTypeIndex, ∀ (S : Type u) [Group S] [Finite S],
    IsQuasisimple S → (S ⧸ Subgroup.center S ≃* d.Group) →
      ∃ m : ℕ, 1 ≤ m ∧ IsQuasirandom S m ∧ Nat.card (ConjClasses S) ≤ C * m ^ s

end NikolovSegal.KeyThm.T1
