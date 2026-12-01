module

public import LeanEval.Ore.Lie.PSU.Three.Field

/-!
Elements of prescribed norm outside `F_q`, and a norm `δ ≠ 1` in `F_q^×` (for `q ≥ 3`).
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q3

open CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {q : ℕ}

theorem exists_gen (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) :
    ∃ g : Kˣ, g ^ (q ^ 2 - 1) = 1 ∧ ∀ m : ℕ, 0 < m → m < q ^ 2 - 1 → g ^ m ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord : orderOf g = Nat.card Kˣ := orderOf_eq_card_of_forall_mem_zpowers hg
  have hcard : Nat.card Kˣ = q ^ 2 - 1 := by
    rw [Nat.card_units, hK]
  refine ⟨g, by rw [← hcard, ← hord]; exact pow_orderOf_eq_one g, fun m hm hlt h => ?_⟩
  have := orderOf_dvd_of_pow_eq_one h
  rw [hord, hcard] at this
  exact absurd (Nat.le_of_dvd hm this) (by omega)

/-- `u σ u = 1` and `u² ≠ 1` -/
theorem exists_norm_one (hσq : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) :
    ∃ u : K, u * σ u = 1 ∧ u ^ 2 ≠ 1 := by
  obtain ⟨g, h1, hg⟩ := exists_gen (K := K) hK hq
  have hq1 : 1 ≤ q := by omega
  refine ⟨((g ^ (q - 1) : Kˣ) : K), ?_, ?_⟩
  · rw [hσq, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_one (α := K)]
    congr 1
    rw [← h1, ← pow_mul, ← pow_add]
    congr 1
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : (r + 1) ^ 2 = r + r * (r + 1) + 1 := by ring
    omega
  · intro h
    have h2 : (g ^ (q - 1)) ^ 2 = 1 := Units.ext (by simpa using h)
    have h' : g ^ (2 * (q - 1)) = 1 := by rw [pow_mul']; exact h2
    exact hg (2 * (q - 1)) (by omega) (by
      have h3 : 2 * (q - 1) + 1 < q ^ 2 := by
        obtain ⟨r, hr⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
        have e : q - 1 = r + 2 := by omega
        rw [e, hr]
        nlinarith
      omega) h'

theorem exists_alpha (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2)
    (hq : 3 ≤ q) {δ : K} (hδ : σ δ = δ) (hδ0 : δ ≠ 0) : ∃ α : K, α * σ α = δ ∧ σ α ≠ α := by
  obtain ⟨a, ha⟩ := norm_surj σ hσq hK hq δ hδ
  by_cases hσa : σ a = a
  · obtain ⟨u, hu, hu2⟩ := exists_norm_one (σ := σ) hσq hK hq
    have ha0 : a ≠ 0 := by rintro rfl; apply hδ0; rw [← ha]; simp
    refine ⟨a * u, ?_, ?_⟩
    · rw [map_mul, hσa]
      calc a * u * (a * σ u) = (a * a) * (u * σ u) := by ring
        _ = δ := by rw [hu, mul_one, ← ha, hσa]
    · intro h
      rw [map_mul, hσa] at h
      have hσu : σ u = u := mul_left_cancel₀ ha0 h
      apply hu2
      rw [sq, ← hu, hσu]
  · exact ⟨a, ha, hσa⟩

theorem exists_delta (hσq : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) :
    ∃ δ : K, σ δ = δ ∧ δ ≠ 0 ∧ δ ≠ 1 := by
  obtain ⟨g, h1, hg⟩ := exists_gen (K := K) hK hq
  refine ⟨((g ^ (q + 1) : Kˣ) : K), ?_, Units.ne_zero _, ?_⟩
  · rw [hσq, ← Units.val_pow_eq_pow_val]
    congr 1
    have : g ^ ((q + 1) * q) = g ^ (q + 1) * g ^ (q ^ 2 - 1) := by
      rw [← pow_add]; congr 1
      have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h2 : (q + 1) * q = q ^ 2 + q := by ring
      omega
    rw [← pow_mul, this, h1, mul_one]
  · intro h
    have h' : g ^ (q + 1) = 1 := Units.ext (by simpa using h)
    exact hg (q + 1) (by omega) (by
      have h2 : 3 * q ≤ q ^ 2 := by nlinarith
      omega) h'

end CFSG.LeanEval.Ore.SUn.Small2.Q3
