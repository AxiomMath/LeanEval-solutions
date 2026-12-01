module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import Mathlib.Order.Atoms
public import Mathlib.GroupTheory.Index

/-! # Simple-group inputs consumed by input C (sub-lead `relcomm`)

* `RelComm.MaxSubgroupGrowthASWeak` (Mann–Shalev, maximal supplements of the socle): lifting
  generation by conjugation at non-abelian chief factors `T^n` with large `T` (NS07 Prop 5.1(ii),
  product type).  This is a copy of `RandomGeneration.MaxSubgroupGrowthASWeak` of the
  random generation development, restated here so that this folder
  builds on its own; the two are definitionally the same statement.
* `KeyThm.TwistedQuasisimple` (NS12 Thm T1, robust twisted commutators; `KeyThm/Interface.lean`):
  the joint "solve inside the generating perturbations" step of the fixed-generator Key Theorem.
* `BoundedGenSimple` (`Inputs/TwoGen.lean`): fppThm (Lemma comm) and `|Aut T| ≤ |T|^c`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

/-- `S` is a socle of `A` in the almost simple sense: a normal non-abelian simple subgroup with
trivial centralizer. -/
def IsASSocle {A : Type u} [Group A] (S : Subgroup A) : Prop :=
  S.Normal ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧ Subgroup.centralizer (S : Set A) = ⊥

/-- Polynomial growth of the maximal subgroups of an almost simple group that supplement the
socle (Mann–Shalev 1996; weak form): at most `t ^ C` of them have index `t`. -/
def MaxSubgroupGrowthASWeak : Prop :=
  ∃ C : ℕ, ∀ (A : Type u) [Group A] [Finite A] (S : Subgroup A), IsASSocle S →
    ∀ t : ℕ, Nat.card {M : Subgroup A // IsCoatom M ∧ M ⊔ S = ⊤ ∧ M.index = t} ≤ t ^ C

end NikolovSegal.RelComm
