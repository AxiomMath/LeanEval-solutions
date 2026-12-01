module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

set_option maxSynthPendingDepth 3

/-!
# Binary quadratic forms and the `M₂(ℤ)`-action

A form `[a, b, c]` is `a x² + b x y + c y²`, stored as a triple. `Q.comp g = Q ∘ g` is the
substitution `(x, y)ᵀ ↦ g (x, y)ᵀ`; it satisfies `(Q ∘ g) ∘ h = Q ∘ (g h)`, and
`disc (Q ∘ g) = det g ^ 2 * disc Q` where `disc [a,b,c] = 4ac - b²` (positive for positive
definite forms).
-/

@[expose] public section

namespace RamanujanPetersson

open Matrix

/-- A binary quadratic form `[a, b, c]`. -/
abbrev QForm := ℤ × ℤ × ℤ

/-- The 2×2 integer matrices. -/
abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ

/-- The modular group. -/
abbrev Gam := Matrix.SpecialLinearGroup (Fin 2) ℤ

namespace QForm

/-- `Q(x, y)`. -/
def eval (Q : QForm) (x y : ℤ) : ℤ := Q.1 * x ^ 2 + Q.2.1 * x * y + Q.2.2 * y ^ 2

/-- `4ac - b²`. -/
def disc (Q : QForm) : ℤ := 4 * Q.1 * Q.2.2 - Q.2.1 ^ 2

/-- `Q ∘ g`: substitute `(x, y)ᵀ ↦ g (x, y)ᵀ`. -/
def comp (Q : QForm) (g : M2) : QForm :=
  (Q.eval (g 0 0) (g 1 0),
   2 * Q.1 * g 0 0 * g 0 1 + Q.2.1 * (g 0 0 * g 1 1 + g 0 1 * g 1 0) + 2 * Q.2.2 * g 1 0 * g 1 1,
   Q.eval (g 0 1) (g 1 1))

/-- Scalar multiple `m • Q`. -/
def smul (m : ℤ) (Q : QForm) : QForm := (m * Q.1, m * Q.2.1, m * Q.2.2)

/-- `m ∣ Q` (all coefficients). -/
def Dvd (m : ℤ) (Q : QForm) : Prop := m ∣ Q.1 ∧ m ∣ Q.2.1 ∧ m ∣ Q.2.2

instance (m : ℤ) (Q : QForm) : Decidable (Dvd m Q) := by unfold Dvd; infer_instance

/-- Division of all coefficients by `m`. -/
def div (Q : QForm) (m : ℤ) : QForm := (Q.1 / m, Q.2.1 / m, Q.2.2 / m)

theorem comp_comp (Q : QForm) (g h : M2) : (Q.comp g).comp h = Q.comp (g * h) := by
  simp only [comp, eval, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem comp_one (Q : QForm) : Q.comp 1 = Q := by
  simp [comp, eval]

theorem disc_comp (Q : QForm) (g : M2) : (Q.comp g).disc = g.det ^ 2 * Q.disc := by
  simp only [disc, comp, eval, Matrix.det_fin_two]
  ring

theorem comp_smul (Q : QForm) (m : ℤ) (g : M2) : (Q.smul m).comp g = (Q.comp g).smul m := by
  simp only [comp, smul, eval, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem comp_scalar (Q : QForm) (m : ℤ) : Q.comp (m • (1 : M2)) = Q.smul (m ^ 2) := by
  simp [comp, smul, eval]
  refine ⟨?_, ?_, ?_⟩ <;> ring

end QForm

end RamanujanPetersson
