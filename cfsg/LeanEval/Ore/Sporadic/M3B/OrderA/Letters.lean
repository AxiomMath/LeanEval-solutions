module

public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv0Base
public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv1
public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv2
public import LeanEval.Ore.Sporadic.M3B.OrderA.Lv3

/-!
# M-3B P9: the letters of the four levels and their packed matrices

The chain `K₀ = ρ(H0) ⊇ K₁ ⊇ K₂ ⊇ K₃ ⊇ 1` with orbit lengths `65520, 12672, 360, 3` on vectors
`v₀, v₁, v₂, v₃`, where `K_{i+1} ≤ Stab_{K_i}(v_i)`.
-/

public section

namespace CFSG.LeanEval.Ore.M3B

open CFSG.LeanEval.Ore.Sporadic

private theorem hp3 : (3 : ℕ) ≤ 128 := by norm_num
private theorem hD3 : 12 * (3 * 3) < 128 := by norm_num

/-- the letters of the four levels -/
@[expose] noncomputable def g1 : ℕ → GL (Fin 12) (ZMod 3) := nextG g0 wl1
@[expose] noncomputable def g2 : ℕ → GL (Fin 12) (ZMod 3) := nextG g1 wl2
@[expose] noncomputable def g3 : ℕ → GL (Fin 12) (ZMod 3) := nextG g2 wl3

theorem wl1_len : wl1.length = 4 := by decide +kernel
theorem wl2_len : wl2.length = 4 := by decide +kernel
theorem wl3_len : wl3.length = 4 := by decide +kernel

theorem hlet1 : ∀ l < 4, letM1.getD l 0 = cM 128 ((g1 l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ∧
    invM1.getD l 0 = cM 128 (((g1 l)⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  intro l hl
  have := pk_next hp3 hD3 g0 3 letM0 invM0 hlet0 hinv0 wl1 hw1
  have e1 : wl1.map (fun w => (pk 128 3 12 (cM 128 1) letM0 invM0 w).1) = letM1 := letM1_eq
  have e2 : wl1.map (fun w => (pk 128 3 12 (cM 128 1) letM0 invM0 w).2) = invM1 := invM1_eq
  rw [e1, e2] at this
  rw [wl1_len] at this
  exact ⟨this.1 l hl, this.2 l hl⟩

theorem hlet2 : ∀ l < 4, letM2.getD l 0 = cM 128 ((g2 l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) ∧
    invM2.getD l 0 = cM 128 (((g2 l)⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  intro l hl
  have := pk_next hp3 hD3 g1 4 letM1 invM1 (fun l hl => (hlet1 l hl).1) (fun l hl => (hlet1 l hl).2) wl2 hw2
  have e1 : wl2.map (fun w => (pk 128 3 12 (cM 128 1) letM1 invM1 w).1) = letM2 := letM2_eq
  have e2 : wl2.map (fun w => (pk 128 3 12 (cM 128 1) letM1 invM1 w).2) = invM2 := invM2_eq
  rw [e1, e2] at this
  rw [wl2_len] at this
  exact ⟨this.1 l hl, this.2 l hl⟩

theorem hlet3 : ∀ l < 4, letM3.getD l 0 = cM 128 ((g3 l : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) := by
  intro l hl
  have := pk_next hp3 hD3 g2 4 letM2 invM2 (fun l hl => (hlet2 l hl).1) (fun l hl => (hlet2 l hl).2) wl3 hw3
  have e1 : wl3.map (fun w => (pk 128 3 12 (cM 128 1) letM2 invM2 w).1) = letM3 := letM3_eq
  have e2 : wl3.map (fun w => (pk 128 3 12 (cM 128 1) letM2 invM2 w).2) = invM3 := invM3_eq
  rw [e1, e2] at this
  rw [wl3_len] at this
  exact this.1 l hl

end CFSG.LeanEval.Ore.M3B
