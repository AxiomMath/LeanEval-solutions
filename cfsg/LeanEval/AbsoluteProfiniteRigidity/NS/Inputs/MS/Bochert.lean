module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.GroupAction.Jordan
public import CFSG.ThirdParty.OddOrder.Isaacs.PermutationGroups.Bochert

/-!
# Bochert's theorem

A primitive permutation group of degree `n` not containing `Alt n` has index at least
`⌊(n+1)/2⌋!` in `Sym n` (Bochert 1889; Dixon–Mortimer, *Permutation Groups*, Thm 3.3B;
Wielandt, *Finite Permutation Groups*, Thm 14.2).  Elementary (no CFSG).
-/

@[expose] public section

namespace NikolovSegal.MS

/-- **Bochert's theorem.** -/
theorem bochert {n : ℕ} (P : Subgroup (Equiv.Perm (Fin n)))
    (hP : MulAction.IsPreprimitive P (Fin n)) (hA : ¬ alternatingGroup (Fin n) ≤ P) :
    Nat.card P * ((n + 1) / 2).factorial ≤ n.factorial := by
  have h := CFSG.FiveTransitive.OddOrder.Isaacs.Ch08.factorial_le_index_of_isPreprimitive hP hA
  rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h
  have h2 := P.card_mul_index
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at h2
  calc Nat.card P * ((n + 1) / 2).factorial ≤ Nat.card P * P.index := Nat.mul_le_mul_left _ h
    _ = n.factorial := h2

end NikolovSegal.MS
