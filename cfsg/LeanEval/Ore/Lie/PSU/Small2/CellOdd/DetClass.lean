module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# C1-odd leaf (I): `det_class_exists` (finite-field scalar algebra)

Given the odd-cell data (`tr1 + σ tr1 = 1`, `σ c0 = -c0`, `κ + σκ + ρ σρ = 0`), the determinant class of
`Δ = 1 + σ(lam) ρ - (σ(tr1) lam σ(lam) + t c0) κ` can be adjusted into `F_q^×` after multiplying by `a`.
`σ` is an involution of the field; `hN`, `hT` are the surjectivity of norm and trace onto the fixed set.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.CellOdd

variable {K : Type*} [Field K]

theorem sigma_ne_zero (σ : K →+* K) (hσσ : ∀ x, σ (σ x) = x) {x : K} (hx : x ≠ 0) : σ x ≠ 0 :=
  fun h => hx (by rw [← hσσ x, h, map_zero])

theorem det_class_rho_zero (σ : K →+* K) (hσσ : ∀ x, σ (σ x) = x)
    (hN : ∀ s, σ s = s → ∃ b, b * σ b = s) (tr1 c0 κ a : K) (htr : tr1 + σ tr1 = 1)
    (hc0 : c0 ≠ 0) (hc0σ : σ c0 = -c0) (hκ : κ ≠ 0) (ha : a ≠ 0) :
    ∃ lam t : K, σ t = t ∧
      (1 + σ lam * 0 - (σ tr1 * lam * σ lam + t * c0) * κ) ≠ 0 ∧
      σ (a * (1 + σ lam * 0 - (σ tr1 * lam * σ lam + t * c0) * κ)) =
        a * (1 + σ lam * 0 - (σ tr1 * lam * σ lam + t * c0) * κ) := by
  obtain ⟨e, he⟩ : ∃ e, e = (1 - a⁻¹) * κ⁻¹ := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = e + σ e := ⟨_, rfl⟩
  obtain ⟨num, hnum⟩ : ∃ num, num = e - σ tr1 * n := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = num / c0 := ⟨_, rfl⟩
  have hσn : σ n = n := by rw [hn, map_add, hσσ, add_comm]
  have hσnum : σ num = -num := by
    rw [hnum, map_sub, map_mul, hσσ, hσn]
    linear_combination (-n) * htr - hn
  have hσt : σ t = t := by
    rw [ht, map_div₀, hσnum, hc0σ, neg_div_neg_eq]
  obtain ⟨lam, hlam⟩ := hN n hσn
  have hcore : σ tr1 * lam * σ lam + t * c0 = e := by
    have h1 : t * c0 = e - σ tr1 * n := by rw [ht, div_mul_cancel₀ _ hc0, hnum]
    rw [mul_assoc, hlam, h1]; ring
  have hΔ : 1 + σ lam * 0 - (σ tr1 * lam * σ lam + t * c0) * κ = a⁻¹ := by
    rw [hcore, he]; field_simp; ring
  refine ⟨lam, t, hσt, ?_, ?_⟩
  · rw [hΔ]; exact inv_ne_zero ha
  · rw [hΔ, mul_inv_cancel₀ ha, map_one]

theorem det_class_rho_ne_i (σ : K →+* K) (hσσ : ∀ x, σ (σ x) = x)
    (tr1 c0 κ ρ a : K) (hc0 : c0 ≠ 0) (hc0σ : σ c0 = -c0) (hκρ : κ + σ κ + ρ * σ ρ = 0)
    (hρ : ρ ≠ 0) (ha : a ≠ 0)
    (hw : σ (a * (c0 * κ)) ≠ a * (c0 * κ)) :
    ∃ lam t : K, σ t = t ∧
      (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ) ≠ 0 ∧
      σ (a * (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ)) =
        a * (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ) := by
  have hσρ : σ ρ ≠ 0 := sigma_ne_zero σ hσσ hρ
  have hσκ : σ κ = -κ - ρ * σ ρ := by linear_combination hκρ
  obtain ⟨t, ht⟩ : ∃ t, t = (a - σ a) / (a * (c0 * κ) - σ (a * (c0 * κ))) := ⟨_, rfl⟩
  have hden : a * (c0 * κ) - σ (a * (c0 * κ)) ≠ 0 := fun h => hw (sub_eq_zero.1 h).symm
  have hσt : σ t = t := by
    rw [ht, map_div₀, map_sub, map_sub, hσσ, hσσ]
    have : σ a - a = -(a - σ a) := by ring
    have h2 : σ (a * (c0 * κ)) - a * (c0 * κ) = -(a * (c0 * κ) - σ (a * (c0 * κ))) := by ring
    rw [this, h2, neg_div_neg_eq]
  have hDelta : (1 + σ 0 * ρ - (σ tr1 * 0 * σ 0 + t * c0) * κ) = 1 - t * (c0 * κ) := by
    rw [map_zero]; ring
  refine ⟨0, t, hσt, ?_, ?_⟩
  · rw [hDelta]
    intro h0
    have h1 : t * (c0 * κ) = 1 := by linear_combination -h0
    have h2 : t * σ (c0 * κ) = 1 := by
      have := congrArg σ h1
      rwa [map_mul, hσt, map_one] at this
    have h3 : σ (c0 * κ) = c0 * κ + c0 * (ρ * σ ρ) := by
      rw [map_mul, hc0σ, hσκ]; ring
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at h1
    rw [h3] at h2
    have : t * (c0 * (ρ * σ ρ)) = 0 := by linear_combination h2 - h1
    rcases mul_eq_zero.1 this with h | h
    · exact ht0 h
    · exact mul_ne_zero hc0 (mul_ne_zero hρ hσρ) h
  · rw [hDelta]
    have e1 : a * (1 - t * (c0 * κ)) = a - t * (a * (c0 * κ)) := by ring
    have htm : t * (a * (c0 * κ) - σ (a * (c0 * κ))) = a - σ a := by
      rw [ht, div_mul_cancel₀ _ hden]
    rw [e1, map_sub, map_mul, hσt]
    linear_combination htm

theorem det_class_rho_ne_ii (σ : K →+* K) (hσσ : ∀ x, σ (σ x) = x)
    (hN : ∀ s, σ s = s → ∃ b, b * σ b = s) (hT : ∀ s, σ s = s → ∃ b, b + σ b = s)
    (tr1 c0 κ ρ a : K) (hc0 : c0 ≠ 0) (hc0σ : σ c0 = -c0)
    (hρ : ρ ≠ 0) (hκ : κ ≠ 0) (ha : a ≠ 0)
    (hw : σ (a * (c0 * κ)) = a * (c0 * κ)) :
    ∃ lam t : K, σ t = t ∧
      (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ) ≠ 0 ∧
      σ (a * (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ)) =
        a * (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ) := by
  obtain ⟨m, hm⟩ : ∃ m, m = a * ρ / c0 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (a * σ tr1 * κ - σ a * tr1 * σ κ) / c0 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (a - σ a) / c0 := ⟨_, rfl⟩
  have hs' : c0 * s = a - σ a := by rw [hs, mul_div_cancel₀ _ hc0]
  have hm' : c0 * m = a * ρ := by rw [hm, mul_div_cancel₀ _ hc0]
  have hr' : c0 * r = a * σ tr1 * κ - σ a * tr1 * σ κ := by rw [hr, mul_div_cancel₀ _ hc0]
  have hsm' : c0 * σ m = -(σ a * σ ρ) := by
    rw [hm, map_div₀, map_mul, hc0σ]; field_simp
  have hσs : σ s = s := by
    rw [hs, map_div₀, map_sub, hσσ, hc0σ]; field_simp; ring
  have hσr : σ r = r := by
    rw [hr, map_div₀, map_sub, map_mul, map_mul, map_mul, map_mul, hσσ, hσσ, hσσ, hc0σ]
    field_simp; ring
  -- the key identity
  have hkey : ∀ lam : K, (a + a * ρ * σ lam - a * σ tr1 * κ * (lam * σ lam)) -
      σ (a + a * ρ * σ lam - a * σ tr1 * κ * (lam * σ lam)) =
      c0 * (s + (m * σ lam + σ m * lam) - r * (lam * σ lam)) := by
    intro lam
    simp only [map_add, map_sub, map_mul, hσσ]
    linear_combination (-1) * hs' - σ lam * hm' - lam * hsm' + (lam * σ lam) * hr'
  -- solve the equation
  have hsolve : ∃ lam : K, s + (m * σ lam + σ m * lam) - r * (lam * σ lam) = 0 := by
    by_cases hr0 : r = 0
    · have hm0 : m ≠ 0 := by
        rw [hm]; exact div_ne_zero (mul_ne_zero ha hρ) hc0
      have hσm0 : σ m ≠ 0 := sigma_ne_zero σ hσσ hm0
      obtain ⟨y, hy⟩ := hT (-s) (by rw [map_neg, hσs])
      refine ⟨σ (y / m), ?_⟩
      rw [hσσ, map_div₀, hr0, zero_mul, sub_zero]
      have e1 : m * (y / m) = y := mul_div_cancel₀ _ hm0
      have e2 : σ m * (σ y / σ m) = σ y := mul_div_cancel₀ _ hσm0
      linear_combination hy + e1 + e2
    · obtain ⟨μ, hμ⟩ : ∃ μ, μ = m / r := ⟨_, rfl⟩
      have hrμ : r * μ = m := by rw [hμ, mul_div_cancel₀ _ hr0]
      have hσμ : σ μ = σ m / r := by rw [hμ, map_div₀, hσr]
      have hrσμ : r * σ μ = σ m := by rw [hσμ, mul_div_cancel₀ _ hr0]
      obtain ⟨τ, hτ⟩ : ∃ τ, τ = s / r + μ * σ μ := ⟨_, rfl⟩
      have hστ : σ τ = τ := by
        rw [hτ, map_add, map_div₀, hσs, hσr, map_mul, hσσ]; ring
      have hrτ : r * τ = s + r * (μ * σ μ) := by
        rw [hτ]; field_simp
      obtain ⟨b, hb⟩ := hN τ hστ
      refine ⟨μ + b, ?_⟩
      rw [map_add]
      linear_combination (-(σ μ + σ b)) * hrμ - (μ + b) * hrσμ - r * hb - hrτ
  obtain ⟨lam, hlam⟩ := hsolve
  obtain ⟨Ev, hEv⟩ : ∃ Ev, Ev = a + a * ρ * σ lam - a * σ tr1 * κ * (lam * σ lam) := ⟨_, rfl⟩
  have hσEv : σ Ev = Ev := by
    have := hkey lam
    rw [← hEv, hlam, mul_zero] at this
    exact (sub_eq_zero.1 this).symm
  have hw0 : a * (c0 * κ) ≠ 0 := mul_ne_zero ha (mul_ne_zero hc0 hκ)
  have hform : ∀ t : K, a * (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ) =
      Ev - t * (a * (c0 * κ)) := by
    intro t; rw [hEv]; ring
  by_cases hE0 : Ev = 0
  · refine ⟨lam, 1, map_one σ, ?_, ?_⟩
    · intro h0
      have := hform 1
      rw [h0, mul_zero, hE0] at this
      exact hw0 (by linear_combination this)
    · rw [hform, map_sub, map_mul, map_one, hσEv, hw]
  · refine ⟨lam, 0, map_zero σ, ?_, ?_⟩
    · intro h0
      have := hform 0
      rw [h0, mul_zero] at this
      exact hE0 (by linear_combination -this)
    · rw [hform, map_sub, map_mul, map_zero, hσEv, hw]

/-- **Leaf (I) of C1-odd.** -/
theorem det_class_exists (σ : K →+* K) (hσσ : ∀ x, σ (σ x) = x)
    (hN : ∀ s, σ s = s → ∃ b, b * σ b = s) (hT : ∀ s, σ s = s → ∃ b, b + σ b = s)
    (tr1 c0 κ ρ a : K) (htr : tr1 + σ tr1 = 1) (hc0 : c0 ≠ 0) (hc0σ : σ c0 = -c0)
    (hκρ : κ + σ κ + ρ * σ ρ = 0) (hne : κ ≠ 0 ∨ ρ ≠ 0) (ha : a ≠ 0) :
    ∃ lam t : K, σ t = t ∧
      (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ) ≠ 0 ∧
      σ (a * (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ)) =
        a * (1 + σ lam * ρ - (σ tr1 * lam * σ lam + t * c0) * κ) := by
  by_cases hρ : ρ = 0
  · subst hρ
    have hκ : κ ≠ 0 := by
      rcases hne with h | h
      · exact h
      · exact absurd rfl h
    exact det_class_rho_zero σ hσσ hN tr1 c0 κ a htr hc0 hc0σ hκ ha
  · have hκ : κ ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_add, zero_add] at hκρ
      exact mul_ne_zero hρ (sigma_ne_zero σ hσσ hρ) hκρ
    by_cases hw : σ (a * (c0 * κ)) = a * (c0 * κ)
    · exact det_class_rho_ne_ii σ hσσ hN hT tr1 c0 κ ρ a hc0 hc0σ hρ hκ ha hw
    · exact det_class_rho_ne_i σ hσσ tr1 c0 κ ρ a hc0 hc0σ hκρ hρ ha hw

end CFSG.LeanEval.Ore.SUn.CellOdd
