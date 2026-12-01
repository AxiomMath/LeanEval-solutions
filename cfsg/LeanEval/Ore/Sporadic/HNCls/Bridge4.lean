module

public import LeanEval.Ore.Sporadic.HNCls.Bridge3
public import CFSG.Sporadic.HN.Local.Labels
import all LeanEval.Ore.Sporadic.HN.A12.Reps
import all LeanEval.Ore.Sporadic.HN.A12.Data
import all LeanEval.Ore.Sporadic.HN.A12.Classes
import all LeanEval.Ore.Sporadic.HN.A12.Alt

/-!
# Bridge, part 4: the isomorphism `A₁₂ ≃* Stab(x₀)`
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.F5 CFSG.Sporadic.HN.Local CFSG.Sporadic.HN.LocalK
open CFSG.Sporadic.HNSchreier _root_.Ore.HNFix CFSG.LeanEval.Ore.HNA12

theorem y3_mem_stabHN : wG 3 ∈ stabHN := by
  rw [(ctuc_hn_point_stabilizer_alternating_twelve).1]
  exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

/-- letters of an `A₁₂`-word: `1 ↦ pOne`, `-1 ↦ pOne⁻¹`, `2 ↦ pTwo`, `-2 ↦ pTwo⁻¹` -/
@[expose] noncomputable def gA (z : ℤ) : alternatingGroup (Fin 12) :=
  if z = 1 then ⟨pOne, pOne_even⟩ else if z = -1 then (⟨pOne, pOne_even⟩ : alternatingGroup (Fin 12))⁻¹
  else if z = 2 then ⟨pTwo, pTwo_even⟩ else if z = -2 then (⟨pTwo, pTwo_even⟩ : alternatingGroup (Fin 12))⁻¹
  else 1

/-- the same letters in `stabHN` -/
@[expose] noncomputable def gS (z : ℤ) : stabHN :=
  if z = 1 then ⟨wG 2, x2_mem_stabHN⟩ else if z = -1 then (⟨wG 2, x2_mem_stabHN⟩ : stabHN)⁻¹
  else if z = 2 then ⟨wG 3, y3_mem_stabHN⟩ else if z = -2 then (⟨wG 3, y3_mem_stabHN⟩ : stabHN)⁻¹
  else 1

theorem thetaS_x : thetaS ⟨wG 2, x2_mem_stabHN⟩ = (⟨pOne, pOne_even⟩ : alternatingGroup (Fin 12)) :=
  Subtype.ext ((ctuc_hn_point_stabilizer_alternating_twelve).2.2.1 x2_mem_stabHN)

theorem thetaS_y : thetaS ⟨wG 3, y3_mem_stabHN⟩ = (⟨pTwo, pTwo_even⟩ : alternatingGroup (Fin 12)) :=
  Subtype.ext ((ctuc_hn_point_stabilizer_alternating_twelve).2.2.2 y3_mem_stabHN)

theorem thetaS_gS (z : ℤ) : thetaS (gS z) = gA z := by
  unfold gS gA
  split_ifs
  · exact thetaS_x
  · rw [map_inv, thetaS_x]
  · exact thetaS_y
  · rw [map_inv, thetaS_y]
  · exact map_one thetaS

-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0 in
/-- the `A₁₂` representatives as words in `pOne, pTwo` (kernel check) -/
theorem uv_prod : ∀ j : Fin 43, ((uvW j).map gA).prod = repA j := by
  decide +kernel

theorem thetaS_symm_repA (j : Fin 43) : thetaS.symm (repA j) = ((uvW j).map gS).prod := by
  apply thetaS.injective
  rw [MulEquiv.apply_symm_apply, map_list_prod, List.map_map]
  have : (thetaS ∘ gS) = gA := funext thetaS_gS
  rw [this, uv_prod]

end CFSG.LeanEval.Ore.HNCls
