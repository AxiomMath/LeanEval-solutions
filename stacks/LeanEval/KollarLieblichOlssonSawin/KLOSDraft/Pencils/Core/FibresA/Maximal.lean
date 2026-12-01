module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

/-!
# Subfields of a field with a discrete valuation: the trace ring is a maximal subring

If `v : K → ℤᵐ⁰` is a valuation and `F ⊆ K` a subfield, then `F ∩ {v ≤ 1}`, when `F ⊄ {v ≤ 1}`, is
a maximal proper subring of `F` (it is the valuation ring of the restricted discrete valuation).
-/

@[expose] public noncomputable section

open WithZero

namespace KLOS.Pencils

variable {K : Type*} [Field K]

theorem log_le_zero_iff {x : ℤᵐ⁰} (hx : x ≠ 0) : x ≤ 1 ↔ log x ≤ 0 := by
  conv_lhs => rw [← exp_log hx]
  rw [← exp_zero, exp_le_exp]

theorem one_lt_iff_log_pos {x : ℤᵐ⁰} (hx : x ≠ 0) : 1 < x ↔ 0 < log x := by
  rw [← not_le, ← not_le, log_le_zero_iff hx]

/-- Maximality: a subring `W` of the subfield `F₀` containing `F₀ ∩ {v ≤ 1}` and an element of
`F₀` of valuation `> 1` is all of `F₀`. -/
theorem le_of_maximal (v : Valuation K ℤᵐ⁰) (F₀ : Subring K) (hinv : ∀ a ∈ F₀, a⁻¹ ∈ F₀)
    (W : Subring K) (hWF : W ≤ F₀) (hV : ∀ a ∈ F₀, v a ≤ 1 → a ∈ W)
    (b : K) (hbW : b ∈ W) (hb : 1 < v b) : F₀ ≤ W := by
  have hb0 : b ≠ 0 := by
    rintro rfl; simp at hb
  -- ν = log ∘ v
  set ν : K → ℤ := fun c => log (v c) with hν
  have hνmul : ∀ c d : K, c ≠ 0 → d ≠ 0 → ν (c * d) = ν c + ν d := fun c d hc hd => by
    simp only [hν, map_mul]
    exact log_mul ((v.ne_zero_iff).2 hc) ((v.ne_zero_iff).2 hd)
  have hνinv : ∀ c : K, ν c⁻¹ = - ν c := fun c => by
    simp only [hν, map_inv₀]; exact log_inv _
  have hνpow : ∀ (c : K) (n : ℕ), ν (c ^ n) = n * ν c := fun c n => by
    simp only [hν, map_pow]; rw [log_pow]; simp
  have hνle : ∀ c : K, c ≠ 0 → (v c ≤ 1 ↔ ν c ≤ 0) := fun c hc =>
    log_le_zero_iff ((v.ne_zero_iff).2 hc)
  have hνpos : ∀ c : K, c ≠ 0 → (1 < v c ↔ 0 < ν c) := fun c hc =>
    one_lt_iff_log_pos ((v.ne_zero_iff).2 hc)
  -- units of the trace ring lie in `W`
  have hunit : ∀ c ∈ F₀, c ≠ 0 → ν c = 0 → c ∈ W ∧ c⁻¹ ∈ W := fun c hc hc0 hν0 =>
    ⟨hV c hc ((hνle c hc0).2 hν0.le), hV c⁻¹ (hinv c hc) ((hνle _ (inv_ne_zero hc0)).2
      (by rw [hνinv, hν0]; simp))⟩
  -- minimal positive pole order
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ t ∈ F₀, t ≠ 0 ∧ ν t = -(n : ℤ) := by
    refine ⟨(ν b).toNat, ?_, b⁻¹, hinv b (hWF hbW), inv_ne_zero hb0, ?_⟩
    · have := (hνpos b hb0).1 hb; omega
    · rw [hνinv]; have := (hνpos b hb0).1 hb; omega
  classical
  set d := Nat.find hex with hd
  obtain ⟨hdpos, t0, ht0F, ht00, hνt0⟩ := Nat.find_spec hex
  have hmin : ∀ n : ℕ, n < d → ¬ (0 < n ∧ ∃ t ∈ F₀, t ≠ 0 ∧ ν t = -(n : ℤ)) :=
    fun n hn => Nat.find_min hex hn
  -- divisibility
  have hdiv : ∀ c ∈ F₀, c ≠ 0 → (d : ℤ) ∣ ν c := by
    intro c hc hc0
    by_contra hnd
    have hr : 0 < ν c % d := by
      have := Int.emod_nonneg (ν c) (by omega : (d : ℤ) ≠ 0)
      rcases this.lt_or_eq with h | h
      · exact h
      · exact absurd (Int.dvd_of_emod_eq_zero h.symm) hnd
    have hrd : ν c % d < d := Int.emod_lt_of_pos _ (by omega)
    set q := ν c / d with hq
    have hcq : c * t0 ^ q ≠ 0 := mul_ne_zero hc0 (zpow_ne_zero _ ht00)
    have hνcq : ν (c * t0 ^ q) = ν c % d := by
      have hzp : ν (t0 ^ q) = q * ν t0 := by
        simp only [hν, map_zpow₀]; rw [log_zpow]; simp [hν]
      rw [hνmul _ _ hc0 (zpow_ne_zero _ ht00), hzp, hνt0]
      have := Int.mul_ediv_add_emod (ν c) d
      nlinarith [this]
    have hF : (c * t0 ^ q)⁻¹ ∈ F₀ := by
      apply hinv
      refine F₀.mul_mem hc ?_
      rcases Int.eq_nat_or_neg q with ⟨n, hn | hn⟩
      · rw [hn, zpow_natCast]; exact F₀.pow_mem ht0F n
      · rw [hn, zpow_neg, zpow_natCast, ← inv_pow]; exact F₀.pow_mem (hinv _ ht0F) n
    refine hmin (ν c % d).toNat (by omega) ⟨by omega, (c * t0 ^ q)⁻¹, hF, inv_ne_zero hcq, ?_⟩
    rw [hνinv, hνcq]; omega
  have ht0W : t0 ∈ W := hV t0 ht0F ((hνle t0 ht00).2 (by rw [hνt0]; omega))
  -- `t0⁻¹ ∈ W`
  have ht0inv : t0⁻¹ ∈ W := by
    obtain ⟨j, hj⟩ := hdiv b (hWF hbW) hb0
    have hjpos : 0 < j := by
      have := (hνpos b hb0).1 hb
      by_contra h; have h := not_lt.1 h; nlinarith
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = (j' : ℤ) := ⟨j.toNat, by omega⟩
    obtain ⟨j'', rfl⟩ : ∃ j'' : ℕ, j' = j'' + 1 := ⟨j' - 1, by omega⟩
    have hu0 : b * t0 ^ (j'' + 1) ≠ 0 := mul_ne_zero hb0 (pow_ne_zero _ ht00)
    have huν : ν (b * t0 ^ (j'' + 1)) = 0 := by
      rw [hνmul _ _ hb0 (pow_ne_zero _ ht00), hνpow, hνt0, hj]; push_cast; ring
    have huF : b * t0 ^ (j'' + 1) ∈ F₀ := F₀.mul_mem (hWF hbW) (F₀.pow_mem ht0F _)
    obtain ⟨-, hu'⟩ := hunit _ huF hu0 huν
    -- `t0⁻¹ = b * u⁻¹ * t0 ^ j''`
    have : t0⁻¹ = b * (b * t0 ^ (j'' + 1))⁻¹ * t0 ^ j'' := by
      field_simp
      ring
    rw [this]
    exact W.mul_mem (W.mul_mem hbW hu') (W.pow_mem ht0W _)
  have hzpow : ∀ m : ℤ, t0 ^ m ∈ W := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨n, hn | hn⟩
    · rw [hn, zpow_natCast]; exact W.pow_mem ht0W n
    · rw [hn, zpow_neg, zpow_natCast, ← inv_pow]; exact W.pow_mem ht0inv n
  intro c hc
  by_cases hc0 : c = 0
  · rw [hc0]; exact W.zero_mem
  obtain ⟨m, hm⟩ := hdiv c hc hc0
  have hcm : c * t0 ^ m ≠ 0 := mul_ne_zero hc0 (zpow_ne_zero _ ht00)
  have hcmν : ν (c * t0 ^ m) = 0 := by
    have hzp : ν (t0 ^ m) = m * ν t0 := by
      simp only [hν, map_zpow₀]; rw [log_zpow]; simp [hν]
    rw [hνmul _ _ hc0 (zpow_ne_zero _ ht00), hzp, hνt0, hm]; ring
  have hcmF : c * t0 ^ m ∈ F₀ := by
    refine F₀.mul_mem hc ?_
    rcases Int.eq_nat_or_neg m with ⟨n, hn | hn⟩
    · rw [hn, zpow_natCast]; exact F₀.pow_mem ht0F n
    · rw [hn, zpow_neg, zpow_natCast, ← inv_pow]; exact F₀.pow_mem (hinv _ ht0F) n
  obtain ⟨hw, -⟩ := hunit _ hcmF hcm hcmν
  have : c = (c * t0 ^ m) * t0 ^ (-m) := by
    rw [mul_assoc, ← zpow_add₀ ht00]; simp
  rw [this]
  exact W.mul_mem hw (hzpow _)

end KLOS.Pencils

end
