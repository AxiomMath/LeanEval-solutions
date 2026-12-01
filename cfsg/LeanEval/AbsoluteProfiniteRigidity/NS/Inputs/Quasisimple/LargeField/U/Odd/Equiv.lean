module

public import Mathlib
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.U.Odd.Aut
public import CFSG.LieType.Universal.Unitary.Comparison

/-!
# Reindexing `Fin (k+1+k) ≃ (Fin k ⊕ Fin k) ⊕ Unit` and the anti-diagonal Gram matrix (node `lfUO-equiv`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.UO

open NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
open Matrix hiding J

/-- index map -/
@[expose] def oddFun (k : ℕ) : (Fin k ⊕ Fin k) ⊕ Unit → Fin (k + 1 + k)
  | Sum.inl (Sum.inl a) => ⟨a.1, by omega⟩
  | Sum.inl (Sum.inr b) => ⟨2 * k - b.1, by omega⟩
  | Sum.inr _ => ⟨k, by omega⟩

/-- the inverse index map -/
@[expose] def oddInv (k : ℕ) (i : Fin (k + 1 + k)) : (Fin k ⊕ Fin k) ⊕ Unit :=
  if h : i.1 < k then Sum.inl (Sum.inl ⟨i.1, h⟩)
  else if h' : i.1 = k then Sum.inr ()
  else Sum.inl (Sum.inr ⟨2 * k - i.1, by have := i.2; omega⟩)

/-- `Fin (k+1+k) ≃ (Fin k ⊕ Fin k) ⊕ Unit` -/
@[expose] def oddEquiv (k : ℕ) : (Fin k ⊕ Fin k) ⊕ Unit ≃ Fin (k + 1 + k) where
  toFun := oddFun k
  invFun := oddInv k
  left_inv x := by
    rcases x with (a | b) | u
    · simp [oddFun, oddInv, a.2]
    · have := b.2
      have h1 : ¬ (2 * k - b.1 < k) := by omega
      have h2 : ¬ (2 * k - b.1 = k) := by omega
      have h3 : 2 * k - (2 * k - b.1) = b.1 := by omega
      simp [oddFun, oddInv, h1, h2, h3]
    · simp [oddFun, oddInv]
  right_inv i := by
    have := i.2
    unfold oddInv
    by_cases h : i.1 < k
    · simp [h, oddFun]
    · by_cases h2 : i.1 = k
      · simp [h, h2, oddFun]; ext; simp [h2]
      · simp [h, h2, oddFun]; ext; dsimp only; omega

theorem gram_eq (k : ℕ) {F : Type*} [Field F] (x y : (Fin k ⊕ Fin k) ⊕ Unit) :
    (GramO F (Fin k) : Matrix _ _ F) x y =
      (antidiag (k + 1 + k) : Matrix (Fin (k + 1 + k)) (Fin (k + 1 + k)) F) (oddEquiv k x) (oddEquiv k y) := by
  rcases x with (a | a) | a <;> rcases y with (b | b) | b <;>
    simp [GramO, J, fromBlocks, Matrix.of_apply, Matrix.one_apply, antidiag, oddEquiv, oddFun,
      Fin.ext_iff, Fin.rev] <;> (try omega) <;> (split_ifs <;> first | rfl | omega)

end NikolovSegal.Quasisimple.LargeField.UO
