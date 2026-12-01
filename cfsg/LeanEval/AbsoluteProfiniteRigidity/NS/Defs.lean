module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Commutator

/-!
# Nikolov–Segal: definitions and the four finite inputs

The proof of strong completeness (`Profinite/Main.lean`) is a reduction, following
Nikolov–Segal, *Generators and commutators in finite groups; abstract quotients of compact groups*
(Invent. Math. 2012, §5.1), to four statements about finite groups, stated here as `Prop`s.
Each is proved from the classification in `Inputs/`.
-/

@[expose] public section

namespace NikolovSegal

universe u

/-- `A` is almost simple: it has a normal non-abelian simple subgroup with trivial centralizer. -/
@[expose] def IsAlmostSimple (A : Type u) [Group A] : Prop :=
  ∃ S : Subgroup A, S.Normal ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧
    Subgroup.centralizer (S : Set A) = ⊥

/-- `T` is a normal subgroup with almost simple quotient. -/
@[expose] def IsAlmostSimpleQuot {G : Type u} [Group G] (T : Subgroup G) : Prop :=
  ∃ _ : T.Normal, IsAlmostSimple (G ⧸ T)

/-- `G₀` of a (finite) group: the intersection of all normal `T` with `G ⧸ T` almost simple. -/
def finG0 (G : Type u) [Group G] : Subgroup G :=
  ⨅ (T : Subgroup G) (_ : IsAlmostSimpleQuot T), T

/-- Product of a list-indexed family, written with `List.ofFn`. -/
abbrev prodFin {G : Type u} [Monoid G] {n : ℕ} (x : Fin n → G) : G :=
  (List.ofFn x).prod

/-- **Input B** (Nikolov–Segal 2007 I, Thm 1.7 with `H = G`; 2012, Thm 1.2):
in a finite `d`-generator group every element of the derived group is a product of `f(d)`
commutators. -/
@[expose] def CommWidthBound : Prop :=
  ∀ d : ℕ, ∃ f : ℕ, ∀ (G : Type u) [Group G] [Finite G] (s : Finset G), s.card ≤ d →
    Subgroup.closure (s : Set G) = ⊤ →
    ∀ g ∈ commutator G, ∃ a b : Fin f → G, g = prodFin fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹

/-- **Input C** (Nikolov–Segal 2012, Thm 1.3): the relative commutator theorem.
Here the twisted commutator is `[h, y] = h⁻¹ y⁻¹ h y` as in the paper. -/
def RelCommBound : Prop :=
  ∀ r d : ℕ, ∃ f : ℕ, ∀ (G : Type u) [Group G] [Finite G] (s : Finset G), s.card ≤ d →
    Subgroup.closure (s : Set G) = ⊤ →
    ∀ H : Subgroup G, H.Normal → H ≤ finG0 G →
    ∀ y : Fin r → G, (∀ i, ∃ j, y j = (y i)⁻¹) →
      H ⊔ Subgroup.closure (Set.range y) = ⊤ →
      commutator G ⊔ Subgroup.closure (Set.range y) = ⊤ →
      ∀ g ∈ ⁅H, (⊤ : Subgroup G)⁆, ∃ h : Fin f → Fin r → H,
        g = prodFin fun k => prodFin fun i => (h k i : G)⁻¹ * (y i)⁻¹ * (h k i : G) * y i

/-- **Input P** (Martinez–Zelmanov, Saxl–Wilson, with Jones): for each `q` there are `B, h` such
that in every non-abelian finite simple group of order `> B` every element is a product of `h`
`q`-th powers. -/
def PowerWidthSimple : Prop :=
  ∀ q : ℕ, 0 < q → ∃ B h : ℕ, ∀ (S : Type u) [Group S] [Finite S], IsSimpleGroup S →
    ¬ IsMulCommutative S → B < Nat.card S →
    ∀ s : S, ∃ x : Fin h → S, s = prodFin fun k => x k ^ q

/-- **Input O** (Schreier conjecture, strong form): there is `ℓ` (in fact `3`) such that an almost
simple finite group modulo its socle has derived length at most `ℓ`. -/
def OutDerivedBound : Prop :=
  ∃ ℓ : ℕ, ∀ (A : Type u) [Group A] [Finite A] (S : Subgroup A), S.Normal → IsSimpleGroup S →
    ¬ IsMulCommutative S → Subgroup.centralizer (S : Set A) = ⊥ → derivedSeries A ℓ ≤ S

end NikolovSegal
