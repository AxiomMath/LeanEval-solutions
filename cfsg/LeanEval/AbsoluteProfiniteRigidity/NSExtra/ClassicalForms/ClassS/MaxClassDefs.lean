module

public import Mathlib

/-!
# Conjugacy classes of maximal subgroups and the minimal index

* `RandomGeneration.maxClassCount G`: the number of conjugacy classes of maximal subgroups of `G`;
* `RandomGeneration.minMaxIndex G`: the least index of a maximal subgroup of `G` (equivalently,
  for finite `G`, of a proper subgroup); `0` if `G` has no maximal subgroup.

These are the two invariants in terms of which the Lie-type case is reduced to the literature
(Liebeck–Martin–Shalev; Landazuri–Seitz, Cooperstein, Kleidman–Liebeck): see `MaxClasses.lean`,
`LieReduction.lean` and `BLUEPRINT.md`, node L.
-/

@[expose] public section

open scoped Pointwise

namespace RandomGeneration

universe u

/-- The number of conjugacy classes of maximal subgroups of `G`: the number of orbits of the
conjugation action `ConjAct G` on `Subgroup G` that consist of maximal subgroups (coatoms). -/
noncomputable def maxClassCount (G : Type u) [Group G] : ℕ :=
  Set.ncard ((fun M : Subgroup G =>
    (Quotient.mk (MulAction.orbitRel (ConjAct G) (Subgroup G)) M)) '' {M | IsCoatom M})

/-- The least index of a maximal subgroup of `G` (`0` if there is none). -/
noncomputable def minMaxIndex (G : Type u) [Group G] : ℕ :=
  sInf ((fun M : Subgroup G => M.index) '' {M | IsCoatom M})

end RandomGeneration
