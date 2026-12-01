module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.KeyThm.Interface
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! # Twisted words (node `kt-qss`)

A *word* is a list of letters; a letter is a name `nm`, a sign `neg` (`true` = inverse) and a
twist `tw ∈ Θ`.  Its value under an assignment `a` of the names to a group `G` on which `Θ`
acts is `(tw • a nm)^{±1}`.  Names are `Sum.inl j` (variables `j : Var`) or `Sum.inr s`
(parameters, one for each vertex `s : P`). -/

@[expose] public section

namespace NikolovSegal.KeyThm.QSS

open scoped Classical

universe u v w

structure Letter (N : Type u) (Θ : Type v) where
  nm : N
  neg : Bool
  tw : Θ

abbrev Word (N : Type u) (Θ : Type v) := List (Letter N Θ)

section Defs

variable {N : Type u} {Θ : Type v} {G : Type w} [Group Θ] [Group G] [MulDistribMulAction Θ G]

/-- Value of a letter. -/
@[expose] noncomputable def Letter.ev (a : N → G) (l : Letter N Θ) : G :=
  if l.neg then (l.tw • a l.nm)⁻¹ else l.tw • a l.nm

/-- Value of a word (the ordered product of the values of its letters). -/
@[expose] noncomputable def Word.ev (a : N → G) (w : Word N Θ) : G := (w.map (Letter.ev a)).prod

end Defs

variable {Var : Type u} {P : Type v} {Θ : Type w}

/-- Number of letters of `w` with name `n` and sign `neg`. -/
@[expose] noncomputable def Word.cnt (w : Word (Var ⊕ P) Θ) (n : Var ⊕ P) (neg : Bool) : ℕ :=
  w.countP fun l => l.nm = n ∧ l.neg = neg

/-- Every variable occurs in `w` either not at all or exactly twice, once positively and once
negatively.  (Parameters are unconstrained.) -/
@[expose] def Word.Balanced (w : Word (Var ⊕ P) Θ) : Prop :=
  ∀ j : Var, w.cnt (Sum.inl j) false = w.cnt (Sum.inl j) true ∧ w.cnt (Sum.inl j) false ≤ 1

/-- Balancedness of a family of words indexed by a finset of vertices. -/
@[expose] def BalancedFam (V : Finset P) (L : P → Word (Var ⊕ P) Θ) : Prop :=
  ∀ j : Var, (∑ s ∈ V, (L s).cnt (Sum.inl j) false) = ∑ s ∈ V, (L s).cnt (Sum.inl j) true ∧
    (∑ s ∈ V, (L s).cnt (Sum.inl j) false) ≤ 1

/-- The variable `j` occurs in `w`. -/
@[expose] def Word.Occ (w : Word (Var ⊕ P) Θ) (j : Var) : Prop := ∃ l ∈ w, l.nm = Sum.inl j

/-- Each parameter `inr s`, `s ∈ V \ {k}`, occurs in `w` exactly once, negatively; no other
parameter occurs. -/
@[expose] def Word.ParOnce (V : Finset P) (k : P) (w : Word (Var ⊕ P) Θ) : Prop :=
  ∀ s : P, w.cnt (Sum.inr s) false = 0 ∧
    w.cnt (Sum.inr s) true = if s ∈ V ∧ s ≠ k then 1 else 0

/-- Two crossing chords: positions `i < j < k < l` with letters `u, v, u, v`, `u ≠ v` variables. -/
@[expose] def Word.Crossing (w : Word (Var ⊕ P) Θ) : Prop :=
  ∃ (i j k l : ℕ) (u v : Var), i < j ∧ j < k ∧ k < l ∧ u ≠ v ∧
    (w[i]?).map (·.nm) = some (Sum.inl u) ∧ (w[j]?).map (·.nm) = some (Sum.inl v) ∧
    (w[k]?).map (·.nm) = some (Sum.inl u) ∧ (w[l]?).map (·.nm) = some (Sum.inl v)

/-- `R` is a *root word* for the system `(V, L)` rooted at `k` (in groups of universe `w'`):
whatever the targets `κ` of the parameters, and whatever the prescribed values `f` of the
variables occurring in `R`, there is an assignment `v` extending `f` on those variables that
solves the equations `L s = κ s` (`s ∈ V`, `s ≠ k`), and every solution has
`value of L k = value of R`. -/
@[expose] def Red.{w'} (Θ : Type w) [Group Θ] (V : Finset P) (L : P → Word (Var ⊕ P) Θ) (k : P)
    (R : Word (Var ⊕ P) Θ) : Prop :=
  ∀ (G : Type w') [Group G] [MulDistribMulAction Θ G] (κ : P → G) (f : Var → G),
    (∃ v : Var → G, (∀ j, R.Occ j → v j = f j) ∧
        ∀ s ∈ V, s ≠ k → Word.ev (Sum.elim v κ) (L s) = κ s) ∧
      ∀ v : Var → G, (∀ s ∈ V, s ≠ k → Word.ev (Sum.elim v κ) (L s) = κ s) →
        Word.ev (Sum.elim v κ) (L k) = Word.ev (Sum.elim v κ) R

end NikolovSegal.KeyThm.QSS
