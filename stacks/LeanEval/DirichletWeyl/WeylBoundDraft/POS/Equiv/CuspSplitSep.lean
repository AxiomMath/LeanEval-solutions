module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Separation of the rows of a cusp parametrisation (pure real-analysis lemmas)
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.CuspSplit

/-! ### Separation of the rows -/

/-- Gap of an affine integer-lattice functional which avoids `(0, δ₀)`. -/
lemma gap_of_disc {c g0 g1 δ0 : ℝ} (hδ : 0 < δ0)
    (hdisc : ∀ r : ℤ × ℤ, c + r.1 * g0 + r.2 * g1 = 0 ∨ δ0 ≤ |c + r.1 * g0 + r.2 * g1|)
    (r r' : ℤ × ℤ) (hne : c + r.1 * g0 + r.2 * g1 ≠ c + r'.1 * g0 + r'.2 * g1) :
    δ0 ≤ |(c + r.1 * g0 + r.2 * g1) - (c + r'.1 * g0 + r'.2 * g1)| := by
  by_contra hlt
  rw [not_le] at hlt
  set T : ℤ × ℤ → ℝ := fun r => c + r.1 * g0 + r.2 * g1 with hT
  have hd : ∀ r : ℤ × ℤ, T r = 0 ∨ δ0 ≤ |T r| := hdisc
  set Δ := T r' - T r with hΔ
  have hΔ0 : Δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hΔlt : |Δ| < δ0 := by rw [hΔ, abs_sub_comm]; exact hlt
  have hlin : ∀ (j : ℤ), T (r.1 + j * (r'.1 - r.1), r.2 + j * (r'.2 - r.2)) = T r + j * Δ := by
    intro j; simp only [hT, hΔ]; push_cast; ring
  set j : ℤ := round (-(T r) / Δ) with hj
  have hr1 : |T r + j * Δ| ≤ |Δ| / 2 := by
    have := abs_sub_round (-(T r) / Δ)
    have e : T r + j * Δ = -(Δ * (-(T r) / Δ - j)) := by field_simp; ring
    rw [e, abs_neg, abs_mul]
    nlinarith [abs_nonneg Δ]
  have h0 : T (r.1 + j * (r'.1 - r.1), r.2 + j * (r'.2 - r.2)) = 0 := by
    rcases hd (r.1 + j * (r'.1 - r.1), r.2 + j * (r'.2 - r.2)) with h | h
    · exact h
    · exfalso
      rw [hlin] at h
      have : 0 < |Δ| := abs_pos.mpr hΔ0
      linarith
  have h1 : T (r.1 + (j + 1) * (r'.1 - r.1), r.2 + (j + 1) * (r'.2 - r.2)) = Δ := by
    have := hlin (j + 1)
    rw [this]
    have h0' := hlin j
    rw [h0'] at h0
    push_cast
    linarith
  rcases hd (r.1 + (j + 1) * (r'.1 - r.1), r.2 + (j + 1) * (r'.2 - r.2)) with h | h
  · exact hΔ0 (h1 ▸ h)
  · rw [h1] at h; linarith

/-- Lower bound for the transversal coordinate along the kernel direction. -/
lemma kernel_gap {g0 g1 h0 h1 : ℝ} (hdet : h0 * g1 - g0 * h1 ≠ 0) (d0 d1 : ℤ)
    (hd : (d0, d1) ≠ ((0 : ℤ), (0 : ℤ))) (hker : (d0 : ℝ) * g0 + (d1 : ℝ) * g1 = 0) :
    |h0 * g1 - g0 * h1| / (|g0| + |g1|) ≤ |(d0 : ℝ) * h0 + (d1 : ℝ) * h1| := by
  have hden : 0 < |g0| + |g1| := by
    by_contra hle
    rw [not_lt] at hle
    have a0 : g0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg g1]) (abs_nonneg g0))
    have a1 : g1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg g0]) (abs_nonneg g1))
    apply hdet; rw [a0, a1]; ring
  rw [div_le_iff₀ hden]
  by_cases hg0 : g0 = 0
  · have hg1 : g1 ≠ 0 := by
      intro h; apply hdet; rw [hg0, h]; ring
    have hd1 : d1 = 0 := by
      have : (d1 : ℝ) * g1 = 0 := by rw [hg0] at hker; linarith
      exact_mod_cast (mul_eq_zero.mp this).resolve_right hg1
    have hd0 : d0 ≠ 0 := by
      intro h; apply hd; rw [h, hd1]
    have hone : (1 : ℝ) ≤ |(d0 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd0
    have key : g1 * ((d0 : ℝ) * h0 + (d1 : ℝ) * h1) = (d0 : ℝ) * (h0 * g1 - g0 * h1) := by linear_combination h1 * hker
    have := congrArg abs key
    rw [abs_mul, abs_mul] at this
    nlinarith [hone, abs_nonneg (h0 * g1 - g0 * h1), abs_nonneg ((d0 : ℝ) * h0 + d1 * h1), abs_nonneg g0,
      abs_nonneg g1, mul_nonneg (abs_nonneg ((d0 : ℝ) * h0 + d1 * h1)) (abs_nonneg g0)]
  · have hd1 : d1 ≠ 0 := by
      intro h
      rw [h] at hker
      have : (d0 : ℝ) = 0 := by
        have : (d0 : ℝ) * g0 = 0 := by simpa using hker
        exact (mul_eq_zero.mp this).resolve_right hg0
      apply hd
      have : d0 = 0 := by exact_mod_cast this
      rw [this, h]
    have hone : (1 : ℝ) ≤ |(d1 : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd1
    have key : g0 * ((d0 : ℝ) * h0 + (d1 : ℝ) * h1) = -((d1 : ℝ) * (h0 * g1 - g0 * h1)) := by linear_combination h0 * hker
    have := congrArg abs key
    rw [abs_mul, abs_neg, abs_mul] at this
    nlinarith [hone, abs_nonneg (h0 * g1 - g0 * h1), abs_nonneg ((d0 : ℝ) * h0 + d1 * h1), abs_nonneg g0,
      abs_nonneg g1, mul_nonneg (abs_nonneg ((d0 : ℝ) * h0 + d1 * h1)) (abs_nonneg g1)]

/-- **Separation of the rows.** -/
lemma sep_rows {c0 c2 h0 h1 g0 g1 δ0 : ℝ} (hδ : 0 < δ0) (hdet : h0 * g1 - g0 * h1 ≠ 0)
    (hdisc : ∀ r : ℤ × ℤ, c2 + r.1 * g0 + r.2 * g1 = 0 ∨ δ0 ≤ |c2 + r.1 * g0 + r.2 * g1|) :
    ∃ e : ℝ, 0 < e ∧ ∀ r r' : ℤ × ℤ, r ≠ r' →
      δ0 ≤ |(c2 + r.1 * g0 + r.2 * g1) - (c2 + r'.1 * g0 + r'.2 * g1)| ∨
      ((c2 + r.1 * g0 + r.2 * g1) = (c2 + r'.1 * g0 + r'.2 * g1) ∧
        e ≤ |(c0 + r.1 * h0 + r.2 * h1) - (c0 + r'.1 * h0 + r'.2 * h1)|) := by
  have hden : 0 < |g0| + |g1| := by
    by_contra hle
    rw [not_lt] at hle
    have a0 : g0 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg g1]) (abs_nonneg g0))
    have a1 : g1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg g0]) (abs_nonneg g1))
    apply hdet; rw [a0, a1]; ring
  refine ⟨|h0 * g1 - g0 * h1| / (|g0| + |g1|), div_pos (abs_pos.mpr hdet) hden, ?_⟩
  intro r r' hne
  by_cases hT : c2 + r.1 * g0 + r.2 * g1 = c2 + r'.1 * g0 + r'.2 * g1
  · right
    refine ⟨hT, ?_⟩
    have hker : ((r.1 - r'.1 : ℤ) : ℝ) * g0 + ((r.2 - r'.2 : ℤ) : ℝ) * g1 = 0 := by
      push_cast; linarith
    have hd : (r.1 - r'.1, r.2 - r'.2) ≠ ((0 : ℤ), (0 : ℤ)) := by
      intro h
      apply hne
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    have := kernel_gap hdet _ _ hd hker
    have e : (c0 + r.1 * h0 + r.2 * h1) - (c0 + r'.1 * h0 + r'.2 * h1) =
        ((r.1 - r'.1 : ℤ) : ℝ) * h0 + ((r.2 - r'.2 : ℤ) : ℝ) * h1 := by push_cast; ring
    rw [e]; exact this
  · left
    exact gap_of_disc hδ hdisc r r' hT

end DirichletWeylBound.POS.CuspSplit
