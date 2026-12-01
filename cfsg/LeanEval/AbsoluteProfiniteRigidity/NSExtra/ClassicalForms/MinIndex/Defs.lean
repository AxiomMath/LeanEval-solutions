module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Atoms

/-!
# Random generation of finite simple groups: definitions

The whole development is organised around one counting statement, `ZetaASBound`
(Liebeck–Martin–Shalev, Duke 2005, at exponent `s = 2`, for almost simple groups):

  for an almost simple `A` with socle `S`, `∑_{M max, S ⊄ M} |A : M|⁻² → 0` as `|S| → ∞`.

It gives both
* random generation of finite simple groups (`Main.lean`, the random generation development), since
  `P(⟨x, y⟩ ≠ G) ≤ ∑_{M max} |G : M|⁻²`, and
* polynomial maximal-subgroup growth `MaxSubgroupGrowthAS` (Mann–Shalev), needed by
  Nikolov–Segal (problem 24, node C), see `Growth.lean`.
-/

@[expose] public section

namespace RandomGeneration

universe u

/-- `A` is almost simple: it has a normal non-abelian simple subgroup with trivial centralizer.
(Same definition as `NikolovSegal.IsAlmostSimple`.) -/
def IsAlmostSimple (A : Type u) [Group A] : Prop :=
  ∃ S : Subgroup A, S.Normal ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧
    Subgroup.centralizer (S : Set A) = ⊥

/-- `S` is a socle of `A` in the almost simple sense. -/
def IsASSocle {A : Type u} [Group A] (S : Subgroup A) : Prop :=
  S.Normal ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧ Subgroup.centralizer (S : Set A) = ⊥

/-- `∑ |A : M|⁻²` over the maximal subgroups `M` of `A` not containing `S`. -/
noncomputable def zeta2 {A : Type u} [Group A] (S : Subgroup A) : ℝ :=
  ∑ᶠ (M : Subgroup A) (_ : IsCoatom M ∧ ¬ S ≤ M), ((M.index : ℝ) ^ 2)⁻¹

/-- **The key counting theorem** (Liebeck–Martin–Shalev at `s = 2`, almost simple form). -/
def ZetaASBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (A : Type u) [Group A] [Finite A] (S : Subgroup A),
    IsASSocle S → N ≤ Nat.card S → zeta2 S ≤ ε

/-- Polynomial maximal-subgroup growth for almost simple groups (Mann–Shalev 1996; the form
requested by Nikolov–Segal node C). -/
def MaxSubgroupGrowthAS : Prop :=
  ∃ C : ℕ, ∀ (A : Type u) [Group A] [Finite A], IsAlmostSimple A →
    ∀ t : ℕ, Nat.card {M : Subgroup A // IsCoatom M ∧ M.index = t} ≤ t ^ C

/-- The weaker variant: only maximal subgroups supplementing the socle are counted. -/
def MaxSubgroupGrowthASWeak : Prop :=
  ∃ C : ℕ, ∀ (A : Type u) [Group A] [Finite A] (S : Subgroup A), IsASSocle S →
    ∀ t : ℕ, Nat.card {M : Subgroup A // IsCoatom M ∧ M ⊔ S = ⊤ ∧ M.index = t} ≤ t ^ C

end RandomGeneration
