module

public import LeanEval.Ore.Sporadic.B3B.NineP3Tbl
public import LeanEval.Ore.Sporadic.B3B.NineSyl
public import LeanEval.Ore.Sporadic.B3B.NineFac

/-!
# 9-layer: every element of order 3 of `S` is conjugate to one of `s_0 … s_3`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

theorem syl3 (hS : Nat.card S = 3317760) :
    ∀ a : S, a ≠ 1 → a * a * a = 1 → ∃ (i : Fin 4) (c : S), c * a * c⁻¹ = repsSn i.val := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hcard, hmem⟩ := P3_card
  intro a ha1 ha3
  have hP : Nat.card (Subgroup.closure {g : S | ∃ p ∈ gpP3, p.2 = g}) =
      3 ^ (Nat.card S).factorization 3 := by
    rw [hcard, hS, fac3_S]; rfl
  have hord : ∃ n, orderOf a = 3 ^ n := by
    refine ⟨1, ?_⟩
    have hd : orderOf a ∣ 3 := orderOf_dvd_of_pow_eq_one (by simpa [pow_succ] using ha3)
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with h | h
    · exact absurd (orderOf_eq_one_iff.1 h) ha1
    · simpa using h
  obtain ⟨g, hg⟩ := conj_into_sylow 3 _ hP a hord
  obtain ⟨i, hi, hrep⟩ := hmem _ hg
  have hp1 : g * a * g⁻¹ ≠ 1 := by
    intro h; apply ha1
    have : a = g⁻¹ * (g * a * g⁻¹) * g := by group
    rw [this, h]; group
  have hp3 : (g * a * g⁻¹) * (g * a * g⁻¹) * (g * a * g⁻¹) = 1 := by
    have : (g * a * g⁻¹) * (g * a * g⁻¹) * (g * a * g⁻¹) = g * (a * a * a) * g⁻¹ := by group
    rw [this, ha3]; group
  have hok := (List.all_eq_true.1 p3_tbl_ok) i (List.mem_range.2 hi)
  obtain ⟨j, w, hj, hw⟩ := p3Ok_sound hrep hp1 hp3 hok
  refine ⟨⟨j, hj⟩, wordS w * g, ?_⟩
  have : wordS w * (g * a * g⁻¹) * (wordS w)⁻¹ = repsSn j := by
    rw [mul_inv_eq_iff_eq_mul, hw]
  rw [← this]; group

end CFSG.LeanEval.Ore.B3B
