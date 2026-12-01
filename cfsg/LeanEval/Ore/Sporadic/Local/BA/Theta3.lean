module

public import LeanEval.Ore.Sporadic.Local.BA.Theta2

/-!
# B-A4: `θ` on the generators `gH` of the `XData`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.Monster.B CFSG.Monster.B.CTIB MulOpposite CFSG.Blueprint CFSG.Blueprint.NativeSporadic

/-- the inverse of a word (reverse, flip `A ↔ A⁻¹`, `B ↔ B⁻¹`) -/
@[expose] def flipL : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | l => l

@[expose] def invW (L : List ℕ) : List ℕ := L.reverse.map flipL

theorem letterE_flip (l : ℕ) : letterE (flipL l) = (letterE l)⁻¹ := by
  rcases l with _ | _ | _ | _ | l
  · rfl
  · simp [flipL, letterE]
  · rfl
  · simp [flipL, letterE]
  · simp [flipL, letterE]

theorem evalWord_invW (L : List ℕ) : evalWord (invW L) = (evalWord L)⁻¹ := by
  simp only [evalWord, invW, List.map_reverse, List.map_map, Function.comp_def, letterE_flip]
  rw [List.prod_inv_reverse]
  simp [List.map_map, Function.comp_def]

/-- the words of the generators `gH 0 ~ cB⁻¹`, `gH 1 ~ dB⁻¹` in `Co2` -/
@[expose] def wordCo2 : Fin 2 → List ℕ := ![invW w1, invW w2]

theorem gH_mem (k : Fin 2) : xdataB'.gH k ∈ KB := by
  rw [show xdataB'.gH k = preB.gH k * preB2.e k from preB2.toXData_gH k]
  exact KB.mul_mem (gHB_mem k) (E_le_H (preB2.e_mem k))

theorem theta_gHB0 : theta ⟨gHB 0, gHB_mem 0⟩ = evalWord (wordCo2 0) := by
  have : (⟨gHB 0, gHB_mem 0⟩ : KB) = ⟨cB, cB_mem⟩⁻¹ := rfl
  rw [this, map_inv, theta_cB]
  exact (evalWord_invW w1).symm

theorem theta_gHB1 : theta ⟨gHB 1, gHB_mem 1⟩ = evalWord (wordCo2 1) := by
  have : (⟨gHB 1, gHB_mem 1⟩ : KB) = ⟨dB, dB_mem⟩⁻¹ := rfl
  rw [this, map_inv, theta_dB]
  exact (evalWord_invW w2).symm

theorem theta_gHB (k : Fin 2) : theta ⟨gHB k, gHB_mem k⟩ = evalWord (wordCo2 k) := by
  fin_cases k
  · exact theta_gHB0
  · exact theta_gHB1

theorem theta_gH (k : Fin 2) : theta ⟨xdataB'.gH k, gH_mem k⟩ = evalWord (wordCo2 k) := by
  have h1 : (⟨xdataB'.gH k, gH_mem k⟩ : KB) = ⟨gHB k, gHB_mem k⟩ * ⟨preB2.e k, E_le_H (preB2.e_mem k)⟩ :=
    Subtype.ext (preB2.toXData_gH k)
  have h2 : theta ⟨preB2.e k, E_le_H (preB2.e_mem k)⟩ = 1 := (theta_eq_one _).2 (preB2.e_mem k)
  rw [h1, map_mul, h2, mul_one]
  exact theta_gHB k

end CFSG.LeanEval.Ore.Sporadic.Local.BA
