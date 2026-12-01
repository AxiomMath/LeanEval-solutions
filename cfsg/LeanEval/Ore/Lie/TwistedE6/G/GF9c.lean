module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Field.MinimalAxioms

/-!
# A computable field with nine elements

`GF9 = F₃[α]/(α² - α - 1)`; an element is `lo + 3·hi` (`lo + hi·α`), with `Nat`-driven operations so
that `decide +kernel` evaluates quickly.  `GF9.ringcard` transfers statements to any field with nine elements.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

/-- `lo + 3 * hi` with `lo, hi < 3` stands for `lo + hi α`, `α² = α + 1` -/
structure GF9 where
  v : Fin 9

namespace GF9

@[expose] def decEq (a b : GF9) : Decidable (a = b) :=
  match a, b with
  | ⟨x⟩, ⟨y⟩ =>
    if h : x.val = y.val then isTrue (by rw [Fin.ext h]) else isFalse (fun e => h (by cases e; rfl))

instance : DecidableEq GF9 := decEq

@[expose] def lo (a : GF9) : ℕ := a.v.val % 3
@[expose] def hi (a : GF9) : ℕ := a.v.val / 3

@[expose] def mk' (l h : ℕ) : GF9 := ⟨⟨l % 3 + 3 * (h % 3), by omega⟩⟩

instance : Fintype GF9 :=
  ⟨(Finset.univ : Finset (Fin 9)).image GF9.mk, fun x => by simp⟩

@[expose] def zero : GF9 := ⟨0⟩
@[expose] def one : GF9 := ⟨1⟩
@[expose] def add (a b : GF9) : GF9 := mk' (a.lo + b.lo) (a.hi + b.hi)
@[expose] def neg (a : GF9) : GF9 := mk' (2 * a.lo) (2 * a.hi)
@[expose] def mul (a b : GF9) : GF9 :=
  mk' (a.lo * b.lo + a.hi * b.hi) (a.lo * b.hi + a.hi * b.lo + a.hi * b.hi)

instance : Zero GF9 := ⟨zero⟩
instance : One GF9 := ⟨one⟩
instance : Add GF9 := ⟨add⟩
instance : Neg GF9 := ⟨neg⟩
instance : Mul GF9 := ⟨mul⟩

/-- inverse by table lookup over the nine elements (`0 ↦ 0`) -/
@[expose] def inv (a : GF9) : GF9 :=
  match a.v.val with
  | 1 => ⟨1⟩ | 2 => ⟨2⟩ | 3 => ⟨5⟩ | 4 => ⟨8⟩ | 5 => ⟨3⟩ | 6 => ⟨7⟩ | 7 => ⟨6⟩ | 8 => ⟨4⟩
  | _ => ⟨0⟩

instance : Inv GF9 := ⟨inv⟩

instance : Field GF9 :=
  Field.ofMinimalAxioms GF9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl (by decide) ⟨⟨0⟩, ⟨1⟩, by decide⟩

theorem card_eq : Fintype.card GF9 = 9 := by
  decide +kernel

theorem natCard_eq : Nat.card GF9 = 9 := by
  rw [Nat.card_eq_fintype_card, card_eq]

theorem ringcard (K : Type) [Field K] [Finite K] (hK : Nat.card K = 9) : Nonempty (GF9 ≃+* K) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hK
  exact ⟨FiniteField.ringEquivOfCardEq (by rw [card_eq, hK])⟩

end GF9

end CFSG.LeanEval.Ore.TwistedE6Core
