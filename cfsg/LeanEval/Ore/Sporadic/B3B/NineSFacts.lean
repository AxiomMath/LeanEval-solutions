module

public import LeanEval.Ore.Sporadic.B3B.NineP9
public import LeanEval.Ore.Sporadic.B3B.NineSyl3
public import LeanEval.Ore.Sporadic.B3B.NineSyl

/-!
# 9-layer: `3`-elements of `S` have order dividing `9`; order-9 elements are conjugate to `A9^±1`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

theorem conj_P3 (hS : Nat.card S = 3317760) (A : S) (hA : ∃ n : ℕ, A ^ (3 ^ n) = 1) :
    ∃ g : S, ∃ i < NP3, RepS (certX treeP3 i) (g * A * g⁻¹) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hcard, hmem⟩ := P3_card
  have hP : Nat.card (Subgroup.closure {g : S | ∃ p ∈ gpP3, p.2 = g}) =
      3 ^ (Nat.card S).factorization 3 := by
    rw [hcard, hS, fac3_S]; rfl
  obtain ⟨n, hn⟩ := hA
  have hord : ∃ j, orderOf A = 3 ^ j := by
    have hd : orderOf A ∣ 3 ^ n := orderOf_dvd_of_pow_eq_one hn
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    exact ⟨j, hj⟩
  obtain ⟨g, hg⟩ := conj_into_sylow 3 _ hP A hord
  obtain ⟨i, hi, hrep⟩ := hmem _ hg
  exact ⟨g, i, hi, hrep⟩

theorem sfact_s3 (hS : Nat.card S = 3317760) :
    ∀ A : S, (∃ n : ℕ, A ^ (3 ^ n) = 1) → A ^ 9 = 1 := by
  intro A hA
  obtain ⟨g, i, hi, hrep⟩ := conj_P3 hS A hA
  have hok := (List.all_eq_true.1 p9_tbl_ok) i (List.mem_range.2 hi)
  have h9 := (p9Ok_sound hrep hok).1
  have : (g * A * g⁻¹) ^ 9 = g * A ^ 9 * g⁻¹ := conj_pow
  rw [this, mul_inv_eq_one] at h9
  have : A ^ 9 = g⁻¹ * g := by
    calc A ^ 9 = g⁻¹ * (g * A ^ 9) := by group
      _ = g⁻¹ * g := by rw [h9]
  simpa using this

theorem sfact_s1 (hS : Nat.card S = 3317760) :
    ∀ A : S, A ^ 9 = 1 → A ^ 3 ≠ 1 → ∃ d : S, d * A * d⁻¹ = A9 ∨ d * A * d⁻¹ = A9⁻¹ := by
  intro A hA9 hA3
  obtain ⟨g, i, hi, hrep⟩ := conj_P3 hS A ⟨2, by simpa using hA9⟩
  have hok := (List.all_eq_true.1 p9_tbl_ok) i (List.mem_range.2 hi)
  have hp3 : (g * A * g⁻¹) ^ 3 ≠ 1 := by
    intro h
    apply hA3
    have : (g * A * g⁻¹) ^ 3 = g * A ^ 3 * g⁻¹ := conj_pow
    rw [this, mul_inv_eq_one] at h
    calc A ^ 3 = g⁻¹ * (g * A ^ 3) := by group
      _ = 1 := by rw [h]; group
  obtain ⟨j, w, hj, hw⟩ := (p9Ok_sound hrep hok).2 hp3
  refine ⟨wordS w * g, ?_⟩
  have : wordS w * (g * A * g⁻¹) * (wordS w)⁻¹ = A9eS j := by
    rw [mul_inv_eq_iff_eq_mul, hw]
  have e : wordS w * g * A * (wordS w * g)⁻¹ = A9eS j := by rw [← this]; group
  unfold A9eS at e
  split_ifs at e
  · exact Or.inl e
  · exact Or.inr e

end CFSG.LeanEval.Ore.B3B
