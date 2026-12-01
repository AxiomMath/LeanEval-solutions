module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith

/-!
# P3c arithmetic for `K = 𝔽_{q²}`, `σ x = x^q`, `q ≥ 4`: the roots `α` (non-fixed, prescribed norm) and `β`
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

theorem exists_alpha_beta {K : Type} [Field K] [Finite K] {σ : K →+* K} {q : ℕ}
    (hσ : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2) (hq : 4 ≤ q) {δ : K} (hδ : σ δ = δ)
    (hδ0 : δ ≠ 0) :
    ∃ α β : K, σ α ≠ α ∧ β ≠ 0 ∧ σ β = β ∧ β ≠ 1 ∧ β ≠ -1 ∧ α * σ α ≠ 1 ∧
      (δ ≠ 1 → α * σ α = δ) := by
  classical
  haveI := Fintype.ofFinite K
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcard : Fintype.card K = q ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  have hq1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hord : orderOf ω = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hω, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  set M : ℤ := (q : ℤ) ^ 2 - 1 with hMdef
  have hMord : (orderOf ω : ℤ) = M := by
    rw [hord, Nat.cast_sub hq1]; push_cast; ring
  have hqz : (4 : ℤ) ≤ q := by exact_mod_cast hq
  have hMpos : 0 < M := by rw [hMdef]; nlinarith
  have key : ∀ n : ℤ, ω ^ n = 1 → M ∣ n := fun n h => by
    rw [← hMord]; exact orderOf_dvd_iff_zpow_eq_one.2 h
  have hM1 : ω ^ M = 1 := orderOf_dvd_iff_zpow_eq_one.1 (by rw [hMord])
  have nd : ∀ n : ℤ, 0 < n → n < M → ¬ M ∣ n := fun n h0 h1 hd => by
    have := Int.le_of_dvd h0 hd; omega
  -- exponent calculus
  set u : ℤ → K := fun n => ((ω ^ n : Kˣ) : K) with hu
  have hu_add : ∀ a b, u (a + b) = u a * u b := fun a b => by
    simp only [hu, zpow_add, Units.val_mul]
  have hσu : ∀ n, σ (u n) = u (n * q) := fun n => by
    rw [hσ]; simp only [hu]
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
  have hu_eq : ∀ a b, u a = u b → M ∣ a - b := fun a b h => by
    apply key
    have : ω ^ a = ω ^ b := Units.ext h
    rw [zpow_sub, this, mul_inv_cancel]
  have hu_shift : ∀ a, u (a + M) = u a := fun a => by
    simp only [hu, zpow_add, hM1, mul_one]
  have hu_ne : ∀ n, u n ≠ 0 := fun n => Units.ne_zero _
  have hu_one : u 0 = 1 := by simp [hu]
  have hβfix : σ (u ((q : ℤ) + 1)) = u ((q : ℤ) + 1) := by
    rw [hσu, ← hu_shift ((q : ℤ) + 1)]
    congr 1; rw [hMdef]; ring
  have hβ1 : u ((q : ℤ) + 1) ≠ 1 := fun h => by
    rw [← hu_one] at h
    exact nd ((q : ℤ) + 1) (by linarith) (by rw [hMdef]; nlinarith) (by simpa using hu_eq _ _ h)
  have hβm1 : u ((q : ℤ) + 1) ≠ -1 := fun h => by
    have h2 : u (((q : ℤ) + 1) + ((q : ℤ) + 1)) = 1 := by
      rw [hu_add, h]; norm_num
    rw [← hu_one] at h2
    exact nd (2 * ((q : ℤ) + 1)) (by linarith) (by rw [hMdef]; nlinarith)
      (by have := hu_eq _ _ h2; simpa [two_mul] using this)
  have hcommon : ∀ n : ℤ, u (n * q) = u n → M ∣ n * ((q : ℤ) - 1) := fun n h => by
    have := hu_eq _ _ h
    have e : n * q - n = n * ((q : ℤ) - 1) := by ring
    rwa [e] at this
  have hMfac : M = ((q : ℤ) - 1) * ((q : ℤ) + 1) := by rw [hMdef]; ring
  have hq1ne : ((q : ℤ) - 1) ≠ 0 := by omega
  have hdvd_q1 : ∀ n : ℤ, M ∣ n * ((q : ℤ) - 1) → ((q : ℤ) + 1) ∣ n := fun n h => by
    rw [hMfac, mul_comm n] at h
    exact (mul_dvd_mul_iff_left hq1ne).1 h
  by_cases hδ1 : δ = 1
  · refine ⟨u 1, u ((q : ℤ) + 1), ?_, hu_ne _, hβfix, hβ1, hβm1, ?_, fun h => absurd hδ1 h⟩
    · intro h
      rw [hσu, one_mul] at h
      have := hdvd_q1 1 (hcommon 1 (by rw [one_mul]; exact h))
      have := Int.le_of_dvd (by norm_num) this
      linarith
    · rw [hσu, ← hu_add, one_mul, add_comm]; exact hβ1
  · obtain ⟨s, hs⟩ : ∃ s : ℤ, ω ^ s = Units.mk0 δ hδ0 := by
      have := Subgroup.mem_zpowers_iff.1 (hω (Units.mk0 δ hδ0))
      exact this
    have hus : u s = δ := by simp only [hu, hs, Units.val_mk0]
    have hfixs : u (s * q) = u s := by rw [← hσu, hus, hδ]
    obtain ⟨j, hj⟩ := hdvd_q1 s (hcommon s hfixs)
    -- choose `t = j` or `j + (q - 1)` so that `q + 1 ∤ t`
    have hex : ∃ t : ℤ, ¬ (((q : ℤ) + 1) ∣ t) ∧ u (t * ((q : ℤ) + 1)) = δ := by
      by_cases hd : ((q : ℤ) + 1) ∣ j
      · refine ⟨j + ((q : ℤ) - 1), fun h => ?_, ?_⟩
        · have h3 := (Int.dvd_add_right hd).1 h
          have := Int.le_of_dvd (by omega) h3
          linarith
        · have e : (j + ((q : ℤ) - 1)) * ((q : ℤ) + 1) = s + M := by
            rw [hj, hMdef]; ring
          rw [e, hu_shift, hus]
      · exact ⟨j, hd, by rw [← hus, hj, mul_comm]⟩
    obtain ⟨t, ht, hNt⟩ := hex
    refine ⟨u t, u ((q : ℤ) + 1), ?_, hu_ne _, hβfix, hβ1, hβm1, ?_, fun _ => ?_⟩
    · intro h
      rw [hσu] at h
      exact ht (hdvd_q1 t (hcommon t h))
    · intro h
      rw [hσu, ← hu_add] at h
      have : u (t + t * q) = δ := by
        rw [← hNt]; congr 1; ring
      exact hδ1 (by rw [← this, h])
    · rw [hσu, ← hu_add, ← hNt]; congr 1; ring

end CFSG.LeanEval.Ore.GLNielsen
