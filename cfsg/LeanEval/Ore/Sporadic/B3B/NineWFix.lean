module

public import LeanEval.Ore.Sporadic.B3B.NineGood2

/-!
# 9-layer witnesses: a fixed vector `v` of `A_W` with `Ω(u_W, v) ≠ 0` (R-transitivity on the fibre)
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

@[expose] def WFIX : List Vl := [[1, 0, 0, 1, 1, 1, 1, 1], [2, 1, 1, 2, 1, 0, 0, 1], [2, 1, 2, 1, 0, 2, 1, 0], [2, 2, 2, 2, 0, 1, 1, 0]]

@[expose] def wfixOk (e : Vl × List Nat × Dg) (v : Vl) : Bool :=
  decide (WFv v) && (mv e.2.2 v == v) && (omC e.1 v % 3 != 0)

theorem WFIX_ok : (WT.zip WFIX).all (fun p => wfixOk p.1 p.2) = true ∧ WFIX.length = WT.length := by
  decide +kernel

theorem Wset_fix : ∀ W ∈ Wset, ∃ v : V, act W.A v = v ∧ Om W.u v ≠ 0 := by
  rintro W ⟨e, he, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hl := WFIX_ok.2
  have hi' : i < WFIX.length := by omega
  have hall := List.all_eq_true.1 WFIX_ok.1 (WT[i], WFIX[i]) (by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]; rfl⟩)
  simp only [wfixOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hall
  obtain ⟨⟨hwf, hfix⟩, hom⟩ := hall
  have hW := (WT_get (wi := i) (e := WT[i]) (List.getElem?_eq_getElem hi)).2.1
  refine ⟨toVec (WFIX[i]'hi'), ?_, ?_⟩
  · exact (act_toVec hW hwf).trans (by rw [hfix])
  · show Om (toVec (WT[i]).1) (toVec (WFIX[i]'hi')) ≠ 0
    rw [Om_toVec]
    intro h0
    apply hom
    have := (ZMod.natCast_eq_zero_iff _ 3).1 h0
    omega

end CFSG.LeanEval.Ore.B3B
