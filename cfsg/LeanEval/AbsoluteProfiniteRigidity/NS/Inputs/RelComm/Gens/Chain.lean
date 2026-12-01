module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Defs
public import Mathlib.GroupTheory.Subgroup.Simple

/-! # GENS: bookkeeping definitions (NS12 Thm `gens`)

* `conjFam y x`: the family `x_{ij}⁻¹ y_i x_{ij}` of conjugates.
* `NonabBig N`: every decomposition of the (non-abelian minimal normal) subgroup `N` into
  commuting simple factors permuted by `G` has at least three factors, i.e. `N` is *not bad*
  (NS12 §2: a chief factor is *bad* if it is a product of one or two simple groups).
* `GoodChain G L`: `L` has a `G`-chief series (built from the bottom, passing to quotients) all of
  whose factors are abelian or not bad.
* `BadProd X`: `X` is a product of distinct bad (two-factor) minimal normal subgroups. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

/-- The family of conjugates `y_i ^ x_{ij} = x_{ij}⁻¹ y_i x_{ij}`. -/
def conjFam {G : Type u} [Group G] {r k : ℕ} (y : Fin r → G) (x : Fin r → Fin k → G) :
    Fin r × Fin k → G :=
  fun p => (x p.1 p.2)⁻¹ * y p.1 * x p.1 p.2

/-- A minimal normal subgroup `N` is *not bad*: every decomposition into commuting non-abelian
simple factors permuted by `G` has at least three factors. -/
def NonabBig {G : Type u} [Group G] (N : Subgroup G) : Prop :=
  ∀ (n : ℕ) (T : Fin n → Subgroup G), (∀ i, T i ≤ N) → (∀ i, IsSimpleGroup (T i)) →
    (∀ i, ¬ IsMulCommutative (T i)) →
    (∀ i j, i ≠ j → ∀ a ∈ T i, ∀ b ∈ T j, a * b = b * a) →
    (⨆ i, T i) = N → Nat.card N = ∏ i, Nat.card (T i) →
    (∀ (x : G) (i : Fin n), ∃ j, (T i).map (MulAut.conj x).toMonoidHom = T j) → 3 ≤ n

/-- `L` has a chief series (read from the bottom, passing to quotients) whose factors are all
abelian or non-abelian and not bad. -/
inductive GoodChain : (G : Type u) → [Group G] → Subgroup G → Prop
  | bot (G : Type u) [Group G] : GoodChain G ⊥
  | step (G : Type u) [Group G] [Finite G] (L N : Subgroup G) [N.Normal] : N ≠ ⊥ → N ≤ L →
      (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) →
      (IsMulCommutative N ∨ NonabBig N) →
      GoodChain (G ⧸ N) (L.map (QuotientGroup.mk' N)) → GoodChain G L

/-- `X` is a product of distinct bad minimal normal subgroups (non-abelian, with a decomposition
into fewer than three simple factors). -/
def BadProd {H : Type u} [Group H] (X : Subgroup H) : Prop :=
  ∃ (n : ℕ) (M : Fin n → Subgroup H), (∀ i, (M i).Normal) ∧ (∀ i, M i ≠ ⊥) ∧
    (∀ i, ∀ P : Subgroup H, P.Normal → P ≤ M i → P = ⊥ ∨ P = M i) ∧
    (∀ i, ¬ IsMulCommutative (M i)) ∧ (∀ i, ¬ NonabBig (M i)) ∧ Function.Injective M ∧
    X = ⨆ i, M i

end NikolovSegal.RelComm
