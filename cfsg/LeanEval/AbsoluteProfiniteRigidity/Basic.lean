module

public import LeanEval.AbsoluteProfiniteRigidity.ChallengeDeps

/-!
# Basic notation for the profinite rigidity of `PSL(2, ℤ[ω])`

Shared notation for all BLUEPRINT nodes: the abbreviation `Γ = PSL(2, ℤ[ω])` (`BianchiGroup 3`) and
the predicate `NotVirtuallySolvable` (a stand-in for Zariski density in `PSL(2, ℂ)`) used by the
nodes D1 and D2. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. of Math. 192 (2020).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission

open Group Polynomial

/-- The group `Γ = PSL(2, ℤ[ω])`. -/
abbrev Γ := BianchiGroup 3

/-- A subgroup is *not virtually solvable* if none of its finite-index subgroups is solvable.
For subgroups of `PSL(2, ℂ)` this is equivalent to Zariski density. -/
def NotVirtuallySolvable {G : Type} [Group G] (L : Subgroup G) : Prop :=
  ∀ H : Subgroup L, H.FiniteIndex → ¬ _root_.IsSolvable H

end AbsoluteProfiniteRigidity.Submission
