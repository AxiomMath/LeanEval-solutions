module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Field.MinimalAxioms

/-!
# A computable field with sixteen elements

`GF16 = F2[x]/(x⁴ + x + 1)`; an element is a 4-bit number (bit `i` = coefficient of `x^i`).
Addition is `xor`; multiplication is carry-less multiplication reduced by `x⁴ = x + 1`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

/-- The field with sixteen elements, as 4-bit numbers. -/
structure GF16 where
  v : Fin 16
  deriving Repr

instance : DecidableEq GF16 := fun a b =>
  if h : a.v = b.v then isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; apply h; rw [e])

namespace GF16

/-- Carry-less product on 4-bit numbers, reduced modulo `x⁴ + x + 1`. -/
@[expose] def mulN (a b : ℕ) : ℕ :=
  let r := (if b % 2 = 1 then a else 0) ^^^ (if b / 2 % 2 = 1 then a * 2 else 0) ^^^
    (if b / 4 % 2 = 1 then a * 4 else 0) ^^^ (if b / 8 % 2 = 1 then a * 8 else 0)
  let c := r / 16
  (r % 16) ^^^ (c ^^^ (c * 2)) % 16

@[expose] def ofN (n : ℕ) : GF16 := ⟨⟨n % 16, Nat.mod_lt _ (by norm_num)⟩⟩

instance : Add GF16 := ⟨fun a b => ofN (a.v.val ^^^ b.v.val)⟩
instance : Mul GF16 := ⟨fun a b => ofN (mulN a.v.val b.v.val)⟩
instance : Zero GF16 := ⟨ofN 0⟩
instance : One GF16 := ⟨ofN 1⟩
instance : Neg GF16 := ⟨id⟩
instance : Inv GF16 :=
  ⟨fun a => ofN (((List.range 16).find? fun b => mulN a.v.val b == 1).getD 0)⟩

instance : Fintype GF16 :=
  Fintype.ofBijective (fun i : Fin 16 => (⟨i⟩ : GF16)) ⟨fun a b h => by simpa using h,
    fun a => ⟨a.v, rfl⟩⟩

instance : Field GF16 :=
  Field.ofMinimalAxioms GF16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨0, 1, by decide +kernel⟩

theorem card_eq : Fintype.card GF16 = 16 := by decide +kernel

theorem ringcard (K : Type) [Field K] [Finite K] (hK : Nat.card K = 16) : Nonempty (GF16 ≃+* K) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hK
  exact ⟨FiniteField.ringEquivOfCardEq (by rw [card_eq, hK])⟩

end GF16

end CFSG.LeanEval.Ore.ExcResidue
