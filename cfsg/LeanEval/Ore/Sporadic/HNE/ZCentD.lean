module

public import LeanEval.Ore.Sporadic.HNE.ZCentB
public import LeanEval.Ore.Sporadic.HNE.ZCentC
public import LeanEval.Ore.Sporadic.HNE.Model2
public import LeanEval.Ore.Sporadic.HNE.Local
public import CFSG.Sporadic.HNOddCore.CTILocal
public import CFSG.Sporadic.HNOddCore.InvRow4b

set_option maxRecDepth 100000

/-!
# `C(2B)`: the central involution `z` of `E = <h1,h2>` is a `2B` element, `|C_J(z)| = 3686400`
-/

public section

namespace CFSG.LeanEval.Ore.HNE

open Matrix CFSG.Sporadic.HNSchreier CFSG.LeanEval.Ore.HNW CFSG.LeanEval.Ore.HNData CFSG.KC.Ord
  CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier.Native CFSG.KD.OrdHN
  CFSG.Sporadic.LySchreier

theorem not_isConj_aJ_zJ : ¬ IsConj aJ zJ := by
  intro h
  have := trace_matJ_isConj h
  rw [trace_zJ, trace_aJ] at this
  exact absurd this (by decide)

theorem card_cent_zJ : Nat.card (Subgroup.centralizer ({zJ} : Set JH)) = 3686400 := by
  have hsq : zJ ^ 2 = 1 := by rw [pow_two]; exact zJ_sq
  rcases CFSG.Sporadic.HNOddCore.isConj_aJ_or_t4J hsq zJ_ne with h | h
  · exact absurd h not_isConj_aJ_zJ
  · obtain ⟨c, hc⟩ := isConj_iff.1 h
    rw [← hc, card_cent_conj]
    exact CFSG.Sporadic.HNOddCore.card_CJ_t4

end CFSG.LeanEval.Ore.HNE
