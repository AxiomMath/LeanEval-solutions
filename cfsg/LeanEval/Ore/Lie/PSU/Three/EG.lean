module

public import Mathlib

/-!
# PSU_3: Ellers–Gordeev criterion

The abstract commutator-in predicate (`IsCommIn.conj`) and `eg_generic`, the generic Ellers–Gordeev criterion for `SU_3`.
-/

public section

namespace CFSG.LeanEval.Ore.SU3

open scoped commutatorElement

variable {G : Type*} [Group G]

/-- `g` is a commutator of two elements of `H`. -/
@[expose] def IsCommIn (H : Subgroup G) (g : G) : Prop :=
  ∃ a ∈ H, ∃ b ∈ H, a * b * a⁻¹ * b⁻¹ = g

theorem IsCommIn.conj {H : Subgroup G} {g : G} (hg : IsCommIn H g) {c : G} (hc : c ∈ H) :
    IsCommIn H (c * g * c⁻¹) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hg
  refine ⟨c * a * c⁻¹, H.mul_mem (H.mul_mem hc ha) (H.inv_mem hc), c * b * c⁻¹,
    H.mul_mem (H.mul_mem hc hb) (H.inv_mem hc), by group⟩

theorem eg_generic (H Q : Subgroup G) (hQH : Q ≤ H) (w h1 h2 : G) (hw : w ∈ H) (hww : w * w = 1)
    (hh1 : h1 ∈ H) (hh2 : h2 = w * h1⁻¹ * w) (hN : ∀ x ∈ Q, h1⁻¹ * x * h1 ∈ Q)
    (c1 : ∀ y ∈ Q, ∃ A ∈ Q, A * h1 * A⁻¹ = h1 * y)
    (c2 : ∀ y ∈ Q, ∃ A ∈ Q, A * h2 * A⁻¹ = h2 * y) :
    ∀ x ∈ Q, ∀ y ∈ Q, IsCommIn H (x * (w * y * w)) := by
  intro x hx y hy
  have hwi : w⁻¹ = w := inv_eq_of_mul_eq_one_right hww
  obtain ⟨A, hA, hAeq⟩ := c1 _ (hN x hx)
  obtain ⟨A', hA', hA'eq⟩ := c2 y hy
  set B := w * A' * w with hB
  have hBi : B⁻¹ = w * A'⁻¹ * w := by
    rw [hB]; simp [mul_inv_rev, hwi, mul_assoc]
  have e1 : x * h1 = A * h1 * A⁻¹ := by
    rw [hAeq]; group
  have e2 : h1⁻¹ * (w * y * w) = B * h1⁻¹ * B⁻¹ := by
    have : B * h1⁻¹ * B⁻¹ = w * (A' * h2 * A'⁻¹) * w := by
      rw [hB, hBi]
      calc w * A' * w * h1⁻¹ * (w * A'⁻¹ * w) = w * A' * (w * h1⁻¹ * w) * A'⁻¹ * w := by group
        _ = _ := by rw [hh2]; group
    rw [this, hA'eq, hh2]
    calc h1⁻¹ * (w * y * w) = (w * w) * h1⁻¹ * (w * y * w) := by rw [hww]; group
      _ = _ := by group
  have key : x * (w * y * w) = A * ⁅h1, A⁻¹ * B⁆ * A⁻¹ := by
    calc x * (w * y * w) = (x * h1) * (h1⁻¹ * (w * y * w)) := by group
      _ = _ := by rw [e1, e2, commutatorElement_def]; group
  rw [key]
  have hBH : B ∈ H := H.mul_mem (H.mul_mem hw (hQH hA')) hw
  have hAH : A ∈ H := hQH hA
  have : IsCommIn H ⁅h1, A⁻¹ * B⁆ :=
    ⟨h1, hh1, A⁻¹ * B, H.mul_mem (H.inv_mem hAH) hBH, by rw [commutatorElement_def]⟩
  exact this.conj hAH

end CFSG.LeanEval.Ore.SU3
