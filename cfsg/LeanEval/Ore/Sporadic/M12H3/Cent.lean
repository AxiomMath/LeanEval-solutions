module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import CFSG.Certificates.Kernel.M12Cent
public import LeanEval.Ore.Sporadic.M12H3.Data

public section

namespace CFSG.LeanEval.Ore.M12H3

open CFSG.GH74.M12.Hyp CFSG.RankThree.PartTwo.Toolkit.M12 CFSG.KC.M12Cent Subgroup

/-- Generalised `KC.M12Cent.card_centralizer_self`: `N` distinct conjugates (by words) and `k`
distinct centralising words with `N * k = |M12|` give `|C(g)| = k`. -/
theorem card_cent_of_check {g : G12} {N k : ℕ} (hNk : N * k = 95040) {W C : List (List ℕ)}
    (hW : W.length = N) (hC : C.length = k)
    (hWk : incr (W.map fun w => keyT (conjN w (tbl g.1))) = true)
    (hCc : C.all (fun w => tmul (wordN w) (tbl g.1) == tmul (tbl g.1) (wordN w)) = true)
    (hCk : incr (C.map fun w => keyT (wordN w)) = true) :
    Nat.card (centralizer ({g} : Set G12)) = k := by
  have hle := CFSG.KC.ConjKeys.card_mul_le_of_conj_keys (⊤ : Subgroup G12) g
    (N := N) (fun j => wG (W.getD j [])) (fun _ _ => mem_top _)
    (fun u : G12 => keyT (tbl u.1)) (fun i hi j hj he => by
      rw [tbl_wG_conj, tbl_wG_conj] at he
      have hi' : i < (W.map fun w => keyT (conjN w (tbl g.1))).length := by
        rw [List.length_map, hW]
        exact hi
      have hj' : j < (W.map fun w => keyT (conjN w (tbl g.1))).length := by
        rw [List.length_map, hW]
        exact hj
      refine idx_eq_of_incr hWk hi' hj' ?_
      rw [List.getElem_map, List.getElem_map, ← List.getD_eq_getElem _ [],
        ← List.getD_eq_getElem _ []]
      exact he)
  rw [top_inf_eq, card_top, CFSG.Sporadic.Mathieu.card_M12] at hle
  have hle2 : Nat.card (centralizer ({g} : Set G12)) ≤ k := by
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | h
      · omega
      · exact h
    refine Nat.le_of_mul_le_mul_left ?_ hN
    omega
  have hge : k ≤ Nat.card (centralizer ({g} : Set G12)) := by
    have hmem : ∀ i : Fin k, wG (C.getD i []) ∈ centralizer ({g} : Set G12) := fun i => by
      rw [mem_centralizer_singleton_iff, eq_iff_tbl, tblG_mul, tblG_mul, tbl_wG]
      have hi : (i : ℕ) < C.length := by rw [hC]; exact i.2
      have := List.all_eq_true.1 hCc _ (List.getElem_mem hi)
      rw [beq_iff_eq] at this
      rw [List.getD_eq_getElem _ _ hi]
      exact this
    have hinj : Function.Injective fun i : Fin k =>
        (⟨wG (C.getD i []), hmem i⟩ : centralizer ({g} : Set G12)) := by
      intro i j he
      have he' := congrArg (fun u : centralizer ({g} : Set G12) => keyT (tbl u.1.1)) he
      simp only [tbl_wG] at he'
      have hi : (i : ℕ) < (C.map fun w => keyT (wordN w)).length := by
        rw [List.length_map, hC]
        exact i.2
      have hj : (j : ℕ) < (C.map fun w => keyT (wordN w)).length := by
        rw [List.length_map, hC]
        exact j.2
      refine Fin.ext (idx_eq_of_incr hCk hi hj ?_)
      rw [List.getElem_map, List.getElem_map, ← List.getD_eq_getElem _ [],
        ← List.getD_eq_getElem _ []]
      exact he'
    have := Nat.card_le_card_of_injective _ hinj
    rwa [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at this
  omega

theorem cent_repA : Nat.card (centralizer ({wG repA} : Set G12)) = 54 :=
  card_cent_of_check (g := wG repA) (N := 1760) (k := 54) (W := WA) (C := CA) (by norm_num)
    (by decide +kernel) (by decide +kernel)
    (by rw [tbl_wG]; decide +kernel) (by rw [tbl_wG]; decide +kernel)
    (by decide +kernel)

theorem cent_repB : Nat.card (centralizer ({wG repB} : Set G12)) = 36 :=
  card_cent_of_check (g := wG repB) (N := 2640) (k := 36) (W := WB) (C := CB) (by norm_num)
    (by decide +kernel) (by decide +kernel)
    (by rw [tbl_wG]; decide +kernel) (by rw [tbl_wG]; decide +kernel)
    (by decide +kernel)

end CFSG.LeanEval.Ore.M12H3

end
