module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Order.Atoms

/-!
# Key Theorem: the facts about (quasi)simple groups that it needs

Interface between the sub-lead `keythm` (Nikolov–Segal 2012, §3 and §4.2; the reduction of
inputs B and C to the facts below) and the sub-lead `quasisimple` (proofs of these facts from
the classification, in `Inputs/Quasisimple/`).  Every fact is stated as a `Prop`; the
corresponding `…_of_classification` theorems live in `Inputs/Quasisimple/Facts.lean`.

All statements are qualitative ("there is a constant") except `TwistedQuasisimple`, where the
exponent `3/5` matters for the Gowers step of Theorem `comm20` (but bounded-order groups are free,
since `ε` may be taken tiny).

Where *quasisimple* rather than simple groups occur, it is unavoidable: the components of a
quasi-semisimple chief section `N` (with `Z(N)` central in `G`) are quasisimple, and central
elements such as `-1 ∈ SL₂(q)` must be reached (Lemma `L3`, Theorem `comm20`).
-/

public section

namespace NikolovSegal.KeyThm

universe u

open scoped Pointwise

/-- `G` is quasisimple: perfect, with simple quotient by the centre. -/
@[expose] def IsQuasisimple (G : Type u) [Group G] : Prop :=
  commutator G = ⊤ ∧ IsSimpleGroup (G ⧸ Subgroup.center G)

/-- `G` is `m`-quasirandom: every complex representation of dimension `< m` is trivial. -/
@[expose] def IsQuasirandom (G : Type u) [Group G] (m : ℕ) : Prop :=
  ∀ n < m, ∀ ρ : G →* GL (Fin n) ℂ, ρ = 1

/-- Twisted commutator `T_{α,β}(x,y) = x⁻¹ y⁻¹ x^α y^β` (NS 2012, §4.1). -/
@[expose] def twistComm {S : Type u} [Group S] (α β : MulAut S) (x y : S) : S :=
  x⁻¹ * y⁻¹ * α x * β y

/-- The constant `λ` of NS 2012, Theorem `T1`, in terms of a quasirandomness degree `m`. -/
@[expose] noncomputable def twistLam (m : ℕ) : ℝ :=
  if 3 ≤ m then (m : ℝ) ^ (-(3 / 5 : ℝ)) else 1

/-- **(Q1) Liebeck–Shalev** (NS 2012, Prop. `conjclass`), qualitative form: for each `n` there is
`c` such that a normal subset `Y ∋ 1` of a non-abelian finite simple group `S` with
`|Y|ⁿ ≥ |S|` satisfies `Y^{*c} = S`. -/
@[expose] def LiebeckShalevCover : Prop :=
  ∀ n : ℕ, ∃ c : ℕ, ∀ (S : Type u) [Group S] [Finite S], IsSimpleGroup S →
    ¬ IsMulCommutative S → ∀ Y : Set S, (1 : S) ∈ Y → (∀ y ∈ Y, ∀ s : S, s * y * s⁻¹ ∈ Y) →
    Nat.card S ≤ Nat.card Y ^ n → ∀ s : S, ∃ x : Fin c → S, (∀ k, x k ∈ Y) ∧ s = prodFin x

/-- **(Q2) Commutator width of quasisimple groups** (NS 2012, Prop. `commwidth`(ii), `δ*`),
qualitative: every element of a finite quasisimple group is a product of `c` commutators. -/
@[expose] def QuasisimpleCommWidth : Prop :=
  ∃ c : ℕ, ∀ (G : Type u) [Group G] [Finite G], IsQuasisimple G →
    ∀ g : G, ∃ a b : Fin c → G, g = prodFin fun k => a k * b k * (a k)⁻¹ * (b k)⁻¹

/-- **(Q3) Twisted commutators in quasisimple groups** (NS 2012, Theorem `T1`): there are
`ε > 0` and `D` such that for every finite quasisimple `S` there is a quasirandomness degree
`m ≥ 2` of `S` with: for all `α, β ∈ Aut(S)^D` and every `X ⊆ (S × S)^D` of density `≥ 1 - ε`,
the set `T_{α,β}(X)` has at least `λ(m)·|S|` elements, `λ(m) = m^{-3/5}` (`m ≥ 3`), `1` (`m = 2`). -/
@[expose] def TwistedQuasisimple : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ D : ℕ, ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
    ∃ m : ℕ, 2 ≤ m ∧ IsQuasirandom S m ∧
      ∀ (α β : Fin D → MulAut S) (X : Set (Fin D → S × S)),
        (1 - ε) * (Nat.card (Fin D → S × S) : ℝ) ≤ Nat.card X →
        twistLam m * Nat.card S ≤
          Nat.card ((fun p : Fin D → S × S => prodFin fun i => twistComm (α i) (β i) (p i).1 (p i).2)
            '' X)

/-- **(Q4) Gowers trick** (Babai–Nikolov–Pyber, Cor. 2.6; CFSG-free), strict form:
in an `m`-quasirandom finite group, `t ≥ 3` subsets with `|G|^t < (∏|Xᵢ|)·m^{t-2}` have
`X₁ ⋯ X_t = G`. -/
@[expose] def GowersTrick : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (m : ℕ), IsQuasirandom G m →
    ∀ (t : ℕ), 3 ≤ t → ∀ X : Fin t → Set G,
      Nat.card G ^ t < (∏ i, Nat.card (X i)) * m ^ (t - 2) →
      ∀ g : G, ∃ x : Fin t → G, (∀ i, x i ∈ X i) ∧ g = prodFin x

/-- **(Q5) Polynomial maximal subgroup growth of almost simple groups** (Liebeck–Shalev /
Mann–Shalev, used through NS 2007 Lemma 5.? `M(e)` in Prop. 5.1(ii), "lifting generators"):
an almost simple group with socle `S` has at most `e^C` maximal subgroups of index `e` not
containing `S`.  **Deep; under review** — the `keythm` sub-lead is looking for a way to avoid it. -/
@[expose] def MaxSubgroupGrowth : Prop :=
  ∃ C : ℕ, ∀ (A : Type u) [Group A] [Finite A] (S : Subgroup A), S.Normal → IsSimpleGroup S →
    ¬ IsMulCommutative S → Subgroup.centralizer (S : Set A) = ⊥ → ∀ e : ℕ,
      Nat.card {B : Subgroup A // IsCoatom B ∧ ¬ S ≤ B ∧ B.index = e} ≤ e ^ C

/-- **(Q6) Size of `Aut(S)`**, qualitative: `|Aut S| ≤ |S|^c` for non-abelian finite simple `S`
(diagonal-type maximal subgroups in NS 2007 Prop. 5.1(ii); goes with (Q5)). -/
@[expose] def AutBound : Prop :=
  ∃ c : ℕ, ∀ (S : Type u) [Group S] [Finite S], IsSimpleGroup S → ¬ IsMulCommutative S →
    Nat.card (MulAut S) ≤ Nat.card S ^ c

/-- **(QS) Twisted commutators in quasisimple groups** (NS 2007 II, Theorem 1.9): there is `D`
such that for every finite quasisimple `S` and all automorphisms `αᵢ, βᵢ` (`i < D`), every element
of `S` is `∏_{i<D} xᵢ⁻¹ yᵢ⁻¹ αᵢ(xᵢ) βᵢ(yᵢ)`.  **This is the only simple-group input of the
`keythm` route** (owner: `quasisimple`). -/
@[expose] def TwistedCoverQS : Prop :=
  ∃ D : ℕ, ∀ (S : Type u) [Group S] [Finite S], IsQuasisimple S →
    ∀ (α β : Fin D → MulAut S) (g : S), ∃ x y : Fin D → S,
      g = prodFin fun i => (x i)⁻¹ * (y i)⁻¹ * α i (x i) * β i (y i)

end NikolovSegal.KeyThm
