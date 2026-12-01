module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Group
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! An integer-valued cyclic rotation inherits a sharp defect bound from
an open-word turn sum.  Scaling the open sum by four keeps the proof integral. -/

namespace Submission.IntegerRotationDefect

variable {G : Type*} [Group G]

/-- Bounded open-score conjugacy error vanishes after applying two squares. -/
theorem conjugacy_invariant
    (q r : G → ℤ)
    (hq : ∀ x y, |q (x * y) - q x - q y| ≤ 2)
    (hqinv : ∀ x, q x⁻¹ = -q x)
    (hclose : ∀ x, |q x - 4 * r x| ≤ 2)
    (hsquare : ∀ x, r (x ^ 2) = 2 * r x)
    (g x : G) : r (g * x * g⁻¹) = r x := by
  have hid : ((g * x * g⁻¹) ^ 2) ^ 2 =
      g * ((x ^ 2) ^ 2) * g⁻¹ := by simp only [pow_two]; group
  have h₁ := abs_le.mp (hq g ((x ^ 2) ^ 2))
  have h₂ := abs_le.mp (hq (g * ((x ^ 2) ^ 2)) g⁻¹)
  have h₃ := abs_le.mp (hclose (((g * x * g⁻¹) ^ 2) ^ 2))
  have h₄ := abs_le.mp (hclose ((x ^ 2) ^ 2))
  rw [hqinv] at h₂
  rw [hid] at h₃
  have hr : r (g * ((x ^ 2) ^ 2) * g⁻¹) = 4 * r (g * x * g⁻¹) := by
    rw [← hid, hsquare, hsquare]
    omega
  rw [hr] at h₃
  rw [hsquare, hsquare] at h₄
  omega

/-- Bounded open-score inverse error vanishes after squaring. -/
theorem inverse_neg
    (q r : G → ℤ)
    (hqinv : ∀ x, q x⁻¹ = -q x)
    (hclose : ∀ x, |q x - 4 * r x| ≤ 2)
    (hsquare : ∀ x, r (x ^ 2) = 2 * r x)
    (x : G) : r x⁻¹ = -r x := by
  have h₁ := abs_le.mp (hclose (x ^ 2))
  have h₂ := abs_le.mp (hclose (x⁻¹ ^ 2))
  rw [hsquare] at h₁ h₂
  rw [inv_pow, hqinv] at h₂
  omega

/-- Two products and a square suffice; integrality removes the need to take a limit. -/
theorem defect_le_one
    (q r : G → ℤ)
    (hq : ∀ x y, |q (x * y) - q x - q y| ≤ 2)
    (hclose : ∀ x, |q x - 4 * r x| ≤ 2)
    (hsquare : ∀ x, r (x ^ 2) = 2 * r x)
    (hconj : ∀ g x, r (g * x * g⁻¹) = r x)
    (x y : G) : |r (x * y) - r x - r y| ≤ 1 := by
  have hid : (x * (y * x * y⁻¹)) * y ^ 2 = (x * y) ^ 2 := by simp only [pow_two]; group
  have h₁ := abs_le.mp (hq x (y * x * y⁻¹))
  have h₂ := abs_le.mp (hq (x * (y * x * y⁻¹)) (y ^ 2))
  have h₃ := abs_le.mp (hclose x)
  have h₄ := abs_le.mp (hclose (y * x * y⁻¹))
  have h₅ := abs_le.mp (hclose (y ^ 2))
  have h₆ := abs_le.mp (hclose ((x * y) ^ 2))
  rw [hid] at h₂
  rw [hconj] at h₄
  rw [hsquare] at h₅ h₆
  apply abs_le.mpr
  omega

/-- Conjugacy invariance and oddness turn the defect bound into a commutator bound. -/
theorem commutator_le_one
    (r : G → ℤ)
    (hdefect : ∀ x y, |r (x * y) - r x - r y| ≤ 1)
    (hconj : ∀ g x, r (g * x * g⁻¹) = r x)
    (hinv : ∀ x, r x⁻¹ = -r x)
    (x y : G) : |r (x * y * x⁻¹ * y⁻¹)| ≤ 1 := by
  have h := hdefect (x * y * x⁻¹) y⁻¹
  rw [hconj, hinv] at h
  simpa only [sub_neg_eq_add, sub_add_cancel] using h

/-- A rotation normalized on a peripheral element excludes nonunit commutator powers. -/
theorem exponent_eq_zero_or_one_or_neg_one
    (r : G → ℤ) (c : G)
    (hcommutator : ∀ x y, |r (x * y * x⁻¹ * y⁻¹)| ≤ 1)
    (hconj : ∀ g x, r (g * x * g⁻¹) = r x)
    (hpower : ∀ n : ℤ, r (c ^ n) = n)
    (x y g : G) (n : ℤ)
    (h : x * y * x⁻¹ * y⁻¹ = g * c ^ n * g⁻¹) :
    n = 0 ∨ n = 1 ∨ n = -1 := by
  have hb := hcommutator x y
  rw [h, hconj, hpower] at hb
  have := abs_le.mp hb
  omega

end Submission.IntegerRotationDefect
