module

public import LeanEval.Ore.Lie.PSU.Small.Swap5
public import LeanEval.Ore.Lie.PSU.Small.Bad3

/-!
# Hilbert 90 for `F_{q²}/F_q` (the hypothesis `hH90` of the swap lemma)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem hilbert90_fin [Finite K] {q : ℕ} (hσ : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2)
    (hq : 2 ≤ q) : ∀ ε : K, ε * σ ε = 1 → ∃ t : K, t ≠ 0 ∧ t = ε * σ t := by
  classical
  haveI := Fintype.ofFinite K
  intro ε hε
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcard : Fintype.card Kˣ = q ^ 2 - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers.2 (hg (Units.mk0 ε hε0)))
  have hεq : ε ^ (q + 1) = 1 := by rw [hσ] at hε; rw [pow_succ, mul_comm]; exact hε
  have h1 : g ^ (k * (q + 1)) = 1 := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, pow_mul, hk]
    simpa using hεq
  rw [← orderOf_dvd_iff_pow_eq_one, hord] at h1
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : (r + 1) ^ 2 = (r + 1 + 1) * r + 1 := by ring
    omega
  rw [hfac, mul_comm k] at h1
  obtain ⟨j, hj⟩ := Nat.dvd_of_mul_dvd_mul_left (by omega) h1
  have hjq : g ^ (j * q) = g ^ k * g ^ j := by
    rw [← pow_add]; congr 1
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hj ⊢
    rw [hj]; ring
  refine ⟨(((g ^ j)⁻¹ : Kˣ) : K), Units.ne_zero _, ?_⟩
  rw [hσ, ← Units.val_pow_eq_pow_val]
  have : ε = ((g ^ k : Kˣ) : K) := by
    have h : g ^ k = Units.mk0 ε hε0 := hk
    rw [h]; rfl
  rw [this, ← Units.val_mul]
  congr 1
  rw [inv_pow, ← pow_mul, hjq, mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
