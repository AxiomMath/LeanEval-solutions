module

public import LeanEval.Ore.Lie.TwistedE6.G.Sl3CovF

/-!
# `SL₃(F₉)` cover: from the chunk checks to all shapes
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open M3

theorem GF9.exists_ofN : ∀ x : GF9, ∃ n, n < 9 ∧ x = GF9.ofN n := by decide +kernel

theorem GF9.ofN_zero_iff (n : ℕ) (h : n < 9) : GF9.ofN n = 0 ↔ n = 0 := by
  revert n; decide +kernel

theorem GF9.exists_unit : ∀ x : GF9, x ≠ 0 → ∃ a, a < 8 ∧ x = GF9.ofN (a + 1) := by decide +kernel

theorem covAt_shape3 {c e Ke : M3 GF9} {cod : ℕ → List ℕ}
    (h : ∀ a < 8, chunk3 c e Ke a (cod a) = true) (z s t : GF9) (hz : z ≠ 0) :
    CovAt c e (shape3 z s t) := by
  obtain ⟨a, ha, rfl⟩ := GF9.exists_unit z hz
  obtain ⟨s', hs', rfl⟩ := GF9.exists_ofN s
  obtain ⟨t', ht', rfl⟩ := GF9.exists_ofN t
  have := h a ha
  unfold chunk3 at this
  simp only [List.all_eq_true, List.mem_range] at this
  exact chk_sound (this s' hs' t' ht')

theorem covAt_shape2 {c e Ke : M3 GF9} {cod : ℕ → List ℕ}
    (h : ∀ a < 8, chunk2 c e Ke a (cod a) = true) (x y u s t : GF9) (hx : x * t = -1) :
    CovAt c e (shape2 x y u s t) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hx
    exact absurd hx (by decide +kernel)
  have ht : t = -(x⁻¹) := by
    field_simp
    linear_combination hx
  obtain ⟨a, ha, rfl⟩ := GF9.exists_unit x hx0
  obtain ⟨y', hy', rfl⟩ := GF9.exists_ofN y
  obtain ⟨u', hu', rfl⟩ := GF9.exists_ofN u
  obtain ⟨s', hs', rfl⟩ := GF9.exists_ofN s
  have := h a ha
  unfold chunk2 at this
  simp only [List.all_eq_true, List.mem_range] at this
  rw [ht]
  exact chk_sound (this y' hy' u' hu' s' hs')

end CFSG.LeanEval.Ore.TwistedE6Core
