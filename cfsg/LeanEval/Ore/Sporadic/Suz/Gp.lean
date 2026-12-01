module

public import LeanEval.Ore.Sporadic.Suz.Chain
public import LeanEval.Ore.Sporadic.Cert

/-!
# Suz on 1782 points, relabelled so that the corpus base `0,1,2,3,4,8` becomes `0,..,5`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.SuzS

open Equiv CFSG.Sporadic.SuzOddCore CFSG.Certificates CFSG.Monster.B.Co2 CFSG.LeanEval.Ore.Sporadic

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The relabelling `5 ↔ 8` on numbers. -/
@[expose] def sw (x : ℕ) : ℕ := if x = 5 then 8 else if x = 8 then 5 else x

theorem sw_sw (x : ℕ) : sw (sw x) = x := by
  unfold sw; split_ifs <;> omega

theorem sw_lt (x : ℕ) (h : x < 1782) : sw x < 1782 := by
  unfold sw; split_ifs <;> omega

@[expose] def ρ0 : Perm (Fin 1782) := Equiv.swap 5 8

theorem ρ0_val (x : Fin 1782) : (ρ0 x : ℕ) = sw x := by
  unfold ρ0 sw
  rw [Equiv.swap_apply_def]
  by_cases h5 : x = 5
  · subst h5; simp
  · by_cases h8 : x = 8
    · subst h8; simp
    · have h5' : (x : ℕ) ≠ 5 := fun h => h5 (Fin.ext h)
      have h8' : (x : ℕ) ≠ 8 := fun h => h8 (Fin.ext h)
      simp [h5, h8, h5', h8']

theorem ρ0_inv : ρ0⁻¹ = ρ0 := by
  unfold ρ0; exact Equiv.swap_inv _ _

/-- `suzM` in the relabelled coordinates. -/
@[expose] def Gp : Subgroup (Perm (Fin 1782)) := suzM.map (MulAut.conj ρ0).toMonoidHom

@[expose] def Ag : Perm (Fin 1782) := ρ0 * suzB0 * ρ0⁻¹
@[expose] def Bg : Perm (Fin 1782) := ρ0 * suzB1 * ρ0⁻¹

theorem mem_Gp_iff (x : Perm (Fin 1782)) : x ∈ Gp ↔ ρ0 * x * ρ0 ∈ suzM := by
  unfold Gp
  rw [Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply, ρ0_inv]

theorem Gp_closure : Gp = Subgroup.closure {Ag, Bg} := by
  unfold Gp suzM
  rw [MonoidHom.map_closure]
  simp [Set.image_insert_eq, Ag, Bg]

theorem card_Gp : Nat.card Gp = 448345497600 := by
  rw [← suzM_card]
  exact Nat.card_congr (MulEquiv.subgroupMap (MulAut.conj ρ0) suzM).toEquiv.symm

theorem conj_val (σ : Perm (Fin 1782)) (x : Fin 1782) :
    ((ρ0 * σ * ρ0⁻¹) x : ℕ) = sw (σ ⟨sw x, sw_lt x x.2⟩ : ℕ) := by
  have h1 : (ρ0⁻¹ x : ℕ) = sw x := by rw [ρ0_inv, ρ0_val]
  have h2 : ρ0⁻¹ x = ⟨sw x, sw_lt x x.2⟩ := Fin.ext h1
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ρ0_val, h2]

theorem cd_conj_eq (t : Array ℕ) (σ : Perm (Fin 1782)) (hrep : Rep 1782 t σ) :
    cd (ρ0 * σ * ρ0⁻¹) = codeL 1782 ((List.range 1782).map fun x => sw (t[sw x]!)) := by
  have hl : Sporadic.lp (ρ0 * σ * ρ0⁻¹) = (List.range 1782).map fun x => sw (t[sw x]!) := by
    unfold Sporadic.lp
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, List.length_map, List.length_range]
    intro i h1 h2
    rw [List.getElem_map, List.getElem_map, List.getElem_finRange, List.getElem_range]
    have hi : i < 1782 := by
      rw [List.length_map, List.length_range] at h2; exact h2
    rw [conj_val, hrep ⟨sw i, sw_lt i hi⟩]
    rfl
  unfold cd
  rw [hl]

end CFSG.LeanEval.Ore.SuzS
