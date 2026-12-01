module

public import LeanEval.Ore.Sporadic.HNCls.Bridge2
public import LeanEval.Ore.Sporadic.HNCls.BridgeData
public import CFSG.Sporadic.HN.Local.Stabilizer
public import CFSG.Sporadic.HNSchreier.Order

/-!
# Bridge, part 3: `Stab_{PH}(x₀) ≅ A₁₂` with `repA j ↦ wordPH (kW j)`
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.F5 CFSG.Sporadic.HN.Local CFSG.Sporadic.HN.LocalK
open CFSG.Sporadic.HNSchreier _root_.Ore.HNFix CFSG.LeanEval.Ore.HNA12

theorem card_Kst_eq : Nat.card Kst = 239500800 := by
  have := ph_pretransitive
  have horb : Nat.card (MulAction.orbit PH x0) = 1140000 := by
    have e : MulAction.orbit PH x0 = Set.univ :=
      Set.eq_univ_of_forall fun y => (ph_orbit_x0 y)
    rw [e, Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  have hos : Nat.card (MulAction.orbit PH x0) * Nat.card (MulAction.stabilizer PH x0) =
      Nat.card PH := by
    rw [Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm]
    exact Subgroup.card_mul_index _
  rw [horb, card_PH] at hos
  show Nat.card (MulAction.stabilizer PH x0) = _
  omega

theorem wordPH_mem_Kst (w : List ℕ) (hw : ∀ l ∈ w, l < 4) (h : evalS w.reverse 0 = 0) :
    wordPH w ∈ Kst := by
  show wordPH w ∈ MulAction.stabilizer PH x0
  rw [MulAction.mem_stabilizer_iff, ph_smul, coe_wordPH]
  refine Fin.ext ?_
  rw [wordPerm_val w hw, ← evalS_reverse]
  exact h

theorem wordPH_conj (c w : List ℕ) (hc : ∀ l ∈ c, l < 4) :
    wordPH c * wordPH w * (wordPH c)⁻¹ = wordPH (c ++ w ++ invW c) := by
  rw [wordPH_append, wordPH_append, wordPH_invW c hc]

theorem cL_lt : ∀ l ∈ cL, l < 4 := by decide +kernel

theorem gen2_mem : wordPH (cL ++ locW 2 ++ invW cL) ∈ Kst :=
  wordPH_mem_Kst _ (fun l hl => by
    simp only [List.mem_append] at hl
    rcases hl with (h | h) | h
    · exact cL_lt l h
    · exact locW_lt 2 l h
    · simp only [invW, List.mem_reverse, List.mem_map] at h
      obtain ⟨m, hm, rfl⟩ := h
      have := cL_lt m hm
      unfold invL; split_ifs <;> omega)
    (by decide +kernel)

theorem gen3_mem : wordPH (cL ++ locW 3 ++ invW cL) ∈ Kst :=
  wordPH_mem_Kst _ (fun l hl => by
    simp only [List.mem_append] at hl
    rcases hl with (h | h) | h
    · exact cL_lt l h
    · exact locW_lt 3 l h
    · simp only [invW, List.mem_reverse, List.mem_map] at h
      obtain ⟨m, hm, rfl⟩ := h
      have := cL_lt m hm
      unfold invL; split_ifs <;> omega)
    (by decide +kernel)

end CFSG.LeanEval.Ore.HNCls
