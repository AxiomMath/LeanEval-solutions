module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton.SR

open Matrix

variable {F : Type} [Field F] {r : ℕ}

/-- The ambient group, in block form `Fin 2 ⊕ Fin r`. -/
abbrev GS (r : ℕ) (F : Type) [Field F] := Matrix.SpecialLinearGroup (Fin 2 ⊕ Fin r) F

/-- The abelian group `V₂ ≅ M_{2×r}(F)`. -/
abbrev PP (r : ℕ) (F : Type) [Field F] := Matrix (Fin 2) (Fin r) F

/-- `1 + X` with `X` in the upper right block. -/
def uG (X : PP r F) : GS r F :=
  ⟨fromBlocks 1 X 0 1, by simp [det_fromBlocks_zero₂₁]⟩

/-- The Levi factor `diag(1, A)`. -/
def lG (A : Matrix.SpecialLinearGroup (Fin r) F) : GS r F :=
  ⟨fromBlocks 1 0 0 (A : Matrix (Fin r) (Fin r) F), by simp [det_fromBlocks_zero₂₁]⟩

theorem uG_add (X Y : PP r F) : uG (X + Y) = uG X * uG Y := by
  apply Subtype.ext
  change _ = fromBlocks 1 X 0 1 * fromBlocks 1 Y 0 1
  simp [uG, fromBlocks_multiply, add_comm]

theorem uG_zero : uG (0 : PP r F) = 1 := by
  apply Subtype.ext
  simp [uG]

theorem lG_mul (A B : Matrix.SpecialLinearGroup (Fin r) F) : lG (A * B) = lG A * lG B := by
  apply Subtype.ext
  change _ = fromBlocks 1 0 0 (A : Matrix (Fin r) (Fin r) F) * fromBlocks 1 0 0 (B : Matrix (Fin r) (Fin r) F)
  simp [lG, fromBlocks_multiply]

theorem lG_one : lG (1 : Matrix.SpecialLinearGroup (Fin r) F) = 1 := by
  apply Subtype.ext
  simp [lG]

theorem uG_mul_lG (X : PP r F) (A : Matrix.SpecialLinearGroup (Fin r) F) :
    uG X * lG A = lG A * uG (X * (A : Matrix (Fin r) (Fin r) F)) := by
  apply Subtype.ext
  change fromBlocks 1 X 0 1 * fromBlocks 1 0 0 (A : Matrix (Fin r) (Fin r) F) =
    fromBlocks 1 0 0 (A : Matrix (Fin r) (Fin r) F) * fromBlocks 1 (X * (A : Matrix (Fin r) (Fin r) F)) 0 1
  simp [fromBlocks_multiply]

theorem uG_injective : Function.Injective (uG : PP r F → GS r F) := by
  intro X Y h
  have := congrArg (fun g : GS r F => (g : Matrix (Fin 2 ⊕ Fin r) (Fin 2 ⊕ Fin r) F)) h
  have := fromBlocks_inj.mp this
  exact this.2.1

end CFSG.Applications.LeanEval.FiveTransitive.Patton.SR
