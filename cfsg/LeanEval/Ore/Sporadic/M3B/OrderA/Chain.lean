module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Letters
public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv0

/-!
# M-3B P9: the lower bound `2 * |Suz| ≤ |ρ(H0)|`

The chain `K₀ = ρ(H0) ⊇ K₁ ⊇ K₂ ⊇ K₃ ⊇ 1` with orbit lengths `65520, 12672, 360, 3` on vectors
`v₀, v₁, v₂, v₃`, where `K_{i+1} ≤ Stab_{K_i}(v_i)`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic

private theorem hp3 : (3 : ℕ) ≤ 128 := by norm_num
private theorem hD3 : 12 * (3 * 3) < 128 := by norm_num

theorem step01 : 65520 * Nat.card (Kof g1 4) ≤ Nat.card (Kof g0 3) := by
  have := step_lb hp3 hD3 g0 3 letM0 invM0 hlet0 hinv0 wl1 hw1 v0 hfix1 chunks0 run0
  rw [wl1_len, sum0] at this
  exact this

theorem step12 : 12672 * Nat.card (Kof g2 4) ≤ Nat.card (Kof g1 4) := by
  have := step_lb hp3 hD3 g1 4 letM1 invM1 (fun l hl => (hlet1 l hl).1) (fun l hl => (hlet1 l hl).2)
    wl2 hw2 v1 hfix2 chunks1 run1
  rw [wl2_len, sum1] at this
  exact this

theorem step23 : 360 * Nat.card (Kof g3 4) ≤ Nat.card (Kof g2 4) := by
  have := step_lb hp3 hD3 g2 4 letM2 invM2 (fun l hl => (hlet2 l hl).1) (fun l hl => (hlet2 l hl).2)
    wl3 hw3 v2 hfix3 chunks2 run2
  rw [wl3_len, sum2] at this
  exact this

theorem step3 : 3 ≤ Nat.card (Kof g3 4) := by
  have := level_lb (D := 128) (p := 3) (d := 12) hp3 hD3 (Kof g3 4) ⊥ bot_le 4 g3
    (fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩) letM3 (fun l hl => (hlet3 l hl))
    v3 (by
      intro σ hσ
      rw [Subgroup.mem_bot] at hσ
      subst hσ
      simp) chunks3 run3
  rw [sum3] at this
  simpa using this

theorem chain_lb : 896690995200 ≤ Nat.card (Kof g0 3) := by
  have h3 := step3
  have h2 := step23
  have h1 := step12
  have h0 := step01
  calc 896690995200 = 65520 * (12672 * (360 * 3)) := by norm_num
    _ ≤ 65520 * (12672 * (360 * Nat.card (Kof g3 4))) := by gcongr
    _ ≤ 65520 * (12672 * Nat.card (Kof g2 4)) := by gcongr
    _ ≤ 65520 * Nat.card (Kof g1 4) := by gcongr
    _ ≤ Nat.card (Kof g0 3) := h0

theorem Kof_g0 : Kof g0 3 = rhoH0.range := by
  rw [rhoH0_range]
  unfold Kof
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    interval_cases l
    · rw [g0_0]; simp
    · rw [g0_1]; simp
    · rw [g0_2]; simp
  · intro hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by norm_num, g0_0.symm⟩
    · exact ⟨1, by norm_num, g0_1.symm⟩
    · exact ⟨2, by norm_num, g0_2.symm⟩

/-- the lower bound of P9: `2 * |Suz| ≤ |ρ(H0)|`. -/
theorem two_mul_suz_le_card_rhoH0_range : 2 * 448345497600 ≤ Nat.card rhoH0.range := by
  rw [← Kof_g0]
  have := chain_lb
  omega

end CFSG.LeanEval.Ore.M3B
