module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.T1.UntwistedRank
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# T1, groups of Lie type: the three inputs of the "outer route"

The outer route (see `BLUEPRINT.md`, section "Outer route") proves robustness of the whole of
`Aut(S)` for a quasisimple group `S` of Lie type in one step: inside the finite group
`Γ = Aut(S)`, the subgroup `Inn(S) ≅ S/Z(S)` has index `e = |Out|`, so
(Clifford, `Outer/Clifford.lean`) the commutator collisions of `Γ` are at most `e^(4D)` times
those of `S/Z`, and (`Outer/Overgroup.lean`) the twisted commutator products of `S` have image of
density `≥ (1-ε)² / (C |Z(S)| e^(4D))`.  This beats `λ = m^(-3/5)` as soon as `|Z(S)| · e` is
polylogarithmic in the quasirandomness degree `m`.  No Lang–Steinberg theory is needed.

The Lie-theoretic inputs are:
* `LieQuasirandomWeak`: a weak Landazuri–Seitz bound `l(S) ≥ q^((r+1)/10) / 10`;
* `LieClassNumberPoly`: `k(S/Z) ≤ C q^(c (r+1))` (feeds `LieClassNumberBound`, hence the bounded
  zeta route `CollisionBounded`);
* `LieOuterPolylog`: `|Out(S/Z)| ≤ C (r+1) (log₂ q + 1)`;
together with `|Z(S)| ≤ 128 (r+1)` (`LieFacts/CenterBound.lean`).  Here `q = d.fieldOrder` and
`r = untwistedRank d.1` (`NikolovSegal.T1.untwistedRank`).

Blueprint node: `Outer/Interface` of the "Outer route for Lie type" in `BLUEPRINT.md`.
References: Nikolov–Segal, Ann. of Math. 165 (2007) (arXiv:1102.3037); Landazuri–Seitz (weak degree bound), Liebeck–Shalev and
Fulman–Guralnick (class numbers), Kleidman–Liebeck (automorphisms and overgroups).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1

universe u

open NikolovSegal.T1 (untwistedRank)

/-- **Weak Landazuri–Seitz**: a quasisimple cover `S` of a group of Lie type of untwisted rank `r`
over `F_q` is `m`-quasirandom for some `m ≥ q^((r+1)/10) / 10`. -/
def LieQuasirandomWeak : Prop :=
  ∀ (d : TauCeti.ValidLieTypeIndex) (S : Type u) [Group S] [Finite S], IsQuasisimple S →
    (S ⧸ Subgroup.center S ≃* d.Group) →
    ∃ m : ℕ, IsQuasirandom S m ∧
      (d.fieldOrder : ℝ) ^ (((untwistedRank d.1 : ℝ) + 1) / 10) ≤ 10 * m

/-- **Class numbers of groups of Lie type** are polynomial in `q^(r+1)`
(crude form of Liebeck–Pyber / Fulman–Guralnick `k ≤ (6q)^r`). -/
def LieClassNumberPoly : Prop :=
  ∃ C c : ℕ, ∀ d : TauCeti.ValidLieTypeIndex,
    Nat.card (ConjClasses d.Group) ≤ C * d.fieldOrder ^ (c * (untwistedRank d.1 + 1))

/-- **Outer automorphism groups** of groups of Lie type are polylogarithmic:
`|Out| = |Outdiag| · |Φ| · |Γ| ≤ C (r+1) (log₂ q + 1)`. -/
def LieOuterPolylog : Prop :=
  ∃ C : ℕ, ∀ d : TauCeti.ValidLieTypeIndex,
    (MulAut.conj (G := d.Group)).range.index ≤
      C * (untwistedRank d.1 + 1) * (Nat.log 2 d.fieldOrder + 1)

end NikolovSegal.KeyThm.T1
