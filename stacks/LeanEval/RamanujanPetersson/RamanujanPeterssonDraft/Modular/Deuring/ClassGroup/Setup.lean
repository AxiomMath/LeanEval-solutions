module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Hurwitz.RedForms
public import Mathlib.RingTheory.ClassGroup.Basic

set_option maxSynthPendingDepth 3

/-!
# Class groups of imaginary quadratic orders: setup

`QOrd O` bundles a domain `O = ℤ ⊕ ℤω` with `ω² = sω - m`, `s² - 4m < 0`. We record the coordinates
`x z, y z` (`z = x + yω`), the conjugation `cj` (`ω ↦ s - ω`) and the norm form.
-/

@[expose] public section

namespace RamanujanPetersson

/-- An imaginary quadratic order `ℤ[ω]`, `ω² = sω - m`, `s² - 4m < 0`. -/
structure QOrd (O : Type*) [CommRing O] where
  ω : O
  s : ℤ
  m : ℤ
  basis : ∀ z : O, ∃! uv : ℤ × ℤ, z = (uv.1 : O) + (uv.2 : O) * ω
  rel : ω ^ 2 = (s : O) * ω - (m : O)
  neg : s ^ 2 - 4 * m < 0

namespace QOrd

variable {O : Type*} [CommRing O] (Q : QOrd O)

/-- The `1`-coordinate. -/
noncomputable def x (z : O) : ℤ := (Q.basis z).choose.1

/-- The `ω`-coordinate. -/
noncomputable def y (z : O) : ℤ := (Q.basis z).choose.2

theorem eq_xy (z : O) : z = (Q.x z : O) + (Q.y z : O) * Q.ω := (Q.basis z).choose_spec.1

theorem coord_unique {z : O} {a b : ℤ} (h : z = (a : O) + (b : O) * Q.ω) : Q.x z = a ∧ Q.y z = b := by
  have h1 := (Q.basis z).choose_spec.2 (a, b) h
  have h2 : (Q.basis z).choose = (a, b) := h1.symm
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

theorem x_add (a b : ℤ) : Q.x ((a : O) + (b : O) * Q.ω) = a := (Q.coord_unique rfl).1

theorem y_add (a b : ℤ) : Q.y ((a : O) + (b : O) * Q.ω) = b := (Q.coord_unique rfl).2

theorem lin_indep {a b : ℤ} (h : (a : O) + (b : O) * Q.ω = 0) : a = 0 ∧ b = 0 := by
  have h2 := Q.coord_unique (z := (a : O) + (b : O) * Q.ω) (a := a) (b := b) rfl
  rw [h] at h2
  have h3 := Q.coord_unique (z := (0 : O)) (a := 0) (b := 0) (by simp)
  exact ⟨h2.1.symm.trans h3.1, h2.2.symm.trans h3.2⟩

theorem cast_ne (Q : QOrd O) {n : ℤ} (hn : n ≠ 0) : (n : O) ≠ 0 := fun h =>
  hn (Q.lin_indep (a := n) (b := 0) (by simpa using h)).1

theorem ext_coord {z w : O} (h1 : Q.x z = Q.x w) (h2 : Q.y z = Q.y w) : z = w := by
  rw [Q.eq_xy z, Q.eq_xy w, h1, h2]

/-- Conjugation `ω ↦ s - ω`. -/
noncomputable def cj (z : O) : O := ((Q.x z + Q.y z * Q.s : ℤ) : O) - (Q.y z : O) * Q.ω

/-- The norm form `x² + sxy + my²`. -/
def nf (a b : ℤ) : ℤ := a ^ 2 + Q.s * a * b + Q.m * b ^ 2

theorem mul_cj (z : O) : z * Q.cj z = ((Q.nf (Q.x z) (Q.y z) : ℤ) : O) := by
  have hz := Q.eq_xy z
  unfold cj nf
  generalize Q.x z = a at hz ⊢
  generalize Q.y z = b at hz ⊢
  subst hz
  push_cast
  linear_combination (-(b : O) ^ 2) * Q.rel

end QOrd

end RamanujanPetersson
