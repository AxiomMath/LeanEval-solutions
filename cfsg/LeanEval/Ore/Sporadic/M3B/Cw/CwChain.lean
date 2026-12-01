module

public import LeanEval.Ore.Sporadic.M3B.Cw.LC2
public import LeanEval.Ore.Sporadic.M3B.Syl.SubLB
public import LeanEval.Ore.Sporadic.M3B.OrderA.Chain

/-!
# M-3B P9: `|⟨C-words⟩| ≥ 6635520 = 23040 · 96 · 3`

The chain `K₀ = ⟨2 words⟩ ⊇ K₁ ⊇ K₂ ⊇ 1` with orbit lengths `23040, 96, 3` (vectors `vC0, vC1, vC2`).
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic

private theorem hp3' : (3 : ℕ) ≤ 128 := by norm_num
private theorem hD3' : 12 * (3 * 3) < 128 := by norm_num

@[expose] noncomputable def gC0 : ℕ → GL (Fin 12) (ZMod 3) := nextG g0 wlC0
@[expose] noncomputable def gC1 : ℕ → GL (Fin 12) (ZMod 3) := nextG gC0 wlC1
@[expose] noncomputable def gC2 : ℕ → GL (Fin 12) (ZMod 3) := nextG gC1 wlC2

theorem wlC0_len : wlC0.length = 2 := by decide +kernel
theorem wlC1_len : wlC1.length = 4 := by decide +kernel
theorem wlC2_len : wlC2.length = 4 := by decide +kernel

theorem hletC0 : ∀ l < 2, letC0.getD l 0 = cM 128 ((gC0 l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ∧
    invC0.getD l 0 = cM 128 (((gC0 l)⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  intro l hl
  have := pk_next hp3' hD3' g0 3 letM0 invM0 hlet0 hinv0 wlC0 hwC0
  have e1 : wlC0.map (fun w => (pk 128 3 12 (cM 128 1) letM0 invM0 w).1) = letC0 := letC0_eq
  have e2 : wlC0.map (fun w => (pk 128 3 12 (cM 128 1) letM0 invM0 w).2) = invC0 := invC0_eq
  rw [e1, e2, wlC0_len] at this
  exact ⟨this.1 l hl, this.2 l hl⟩

theorem hletC1 : ∀ l < 4, letC1.getD l 0 = cM 128 ((gC1 l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ∧
    invC1.getD l 0 = cM 128 (((gC1 l)⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  intro l hl
  have := pk_next hp3' hD3' gC0 2 letC0 invC0 (fun l hl => (hletC0 l hl).1) (fun l hl => (hletC0 l hl).2) wlC1 hwC1
  have e1 : wlC1.map (fun w => (pk 128 3 12 (cM 128 1) letC0 invC0 w).1) = letC1 := letC1_eq
  have e2 : wlC1.map (fun w => (pk 128 3 12 (cM 128 1) letC0 invC0 w).2) = invC1 := invC1_eq
  rw [e1, e2, wlC1_len] at this
  exact ⟨this.1 l hl, this.2 l hl⟩

theorem hletC2 : ∀ l < 4, letC2.getD l 0 = cM 128 ((gC2 l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  intro l hl
  have := pk_next hp3' hD3' gC1 4 letC1 invC1 (fun l hl => (hletC1 l hl).1) (fun l hl => (hletC1 l hl).2) wlC2 hwC2
  have e1 : wlC2.map (fun w => (pk 128 3 12 (cM 128 1) letC1 invC1 w).1) = letC2 := letC2_eq
  have e2 : wlC2.map (fun w => (pk 128 3 12 (cM 128 1) letC1 invC1 w).2) = invC2 := invC2_eq
  rw [e1, e2, wlC2_len] at this
  exact this.1 l hl

theorem stepC01 : 23040 * Nat.card (Kof gC1 4) ≤ Nat.card (Kof gC0 2) := by
  have := step_lb hp3' hD3' gC0 2 letC0 invC0 (fun l hl => (hletC0 l hl).1) (fun l hl => (hletC0 l hl).2)
    wlC1 hwC1 vC0 hfixC1 chunksC0 runC0
  rw [wlC1_len, sumC0] at this
  exact this

theorem stepC12 : 96 * Nat.card (Kof gC2 4) ≤ Nat.card (Kof gC1 4) := by
  have := step_lb hp3' hD3' gC1 4 letC1 invC1 (fun l hl => (hletC1 l hl).1) (fun l hl => (hletC1 l hl).2)
    wlC2 hwC2 vC1 hfixC2 chunksC1 runC1
  rw [wlC2_len, sumC1] at this
  exact this

theorem stepC2 : 3 ≤ Nat.card (Kof gC2 4) := by
  have := level_lb (D := 128) (p := 3) (d := 12) hp3' hD3' (Kof gC2 4) ⊥ bot_le 4 gC2
    (fun l hl => Subgroup.subset_closure ⟨l, hl, rfl⟩) letC2 (fun l hl => (hletC2 l hl))
    vC2 (by
      intro σ hσ
      rw [Subgroup.mem_bot] at hσ
      subst hσ
      simp) chunksC2 runC2
  rw [sumC2] at this
  simpa using this

theorem cw_chain_lb : 6635520 ≤ Nat.card (WS wlC0) := by
  have h2 := stepC2
  have h1 := stepC12
  have h0 := stepC01
  have e : WS wlC0 = Kof gC0 2 := by unfold WS gC0; rw [wlC0_len]
  rw [e]
  calc 6635520 = 23040 * (96 * 3) := by norm_num
    _ ≤ 23040 * (96 * Nat.card (Kof gC2 4)) := by gcongr
    _ ≤ 23040 * Nat.card (Kof gC1 4) := by gcongr
    _ ≤ Nat.card (Kof gC0 2) := h0

end CFSG.LeanEval.Ore.M3B
