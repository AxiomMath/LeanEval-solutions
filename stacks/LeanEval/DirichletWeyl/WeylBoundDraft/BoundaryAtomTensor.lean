module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryAtomData

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.BoundaryAtomTensor

open Complex CharacterCRT BoundaryAtomData

/-- Literal CRT tensor row, in the original c,d coordinate order. -/
noncomputable def value {m n : ℕ} (h : m.Coprime n)
    (A : ZMod m × ZMod m → ℂ) (B : ZMod n × ZMod n → ℂ) :
    ZMod (m*n) × ZMod (m*n) → ℂ := fun cd =>
  A (((ZMod.chineseRemainder h) cd.1).1, ((ZMod.chineseRemainder h) cd.2).1) *
  B (((ZMod.chineseRemainder h) cd.1).2, ((ZMod.chineseRemainder h) cd.2).2)

/-- The elementary-atom spans are closed under the genuine CRT tensor operation. -/
theorem mem_generated {m n : ℕ} (h : m.Coprime n)
    (χ : DirichletCharacter ℂ (m*n)) (A : ZMod m × ZMod m → ℂ)
    (B : ZMod n × ZMod n → ℂ)
    (hA : A ∈ generated (leftFactor (ZMod.chineseRemainder h) χ))
    (hB : B ∈ generated (rightFactor (ZMod.chineseRemainder h) χ)) :
    value h A B ∈ generated χ := by
  refine Submodule.span_induction₂ (p := fun A B _ _ => value h A B ∈ generated χ)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA hB
  · intro A B hA hB
    exact BoundaryAtomData.mem_generated (Atom.tensor h χ hA hB)
  · intro B _
    have he : value h 0 B = 0 := by funext cd; simp [value]
    rw [he]
    exact (generated χ).zero_mem
  · intro A _
    have he : value h A 0 = 0 := by funext cd; simp [value]
    rw [he]
    exact (generated χ).zero_mem
  · intro A B C _ _ _ hA hB
    have he : value h (A+B) C = value h A C + value h B C := by
      funext cd; simp [value, add_mul]
    rw [he]
    exact (generated χ).add_mem hA hB
  · intro A B C _ _ _ hB hC
    have he : value h A (B+C) = value h A B + value h A C := by
      funext cd; simp [value, mul_add]
    rw [he]
    exact (generated χ).add_mem hB hC
  · intro z A B _ _ hAB
    have he : value h (z • A) B = z • value h A B := by
      funext cd; simp [value, mul_assoc]
    rw [he]
    exact (generated χ).smul_mem z hAB
  · intro z A B _ _ hAB
    have he : value h A (z • B) = z • value h A B := by
      funext cd; simp [value, mul_left_comm]
    rw [he]
    exact (generated χ).smul_mem z hAB

end DirichletWeylBound.BoundaryAtomTensor
