module

public import LeanEval.Ore.Sporadic.Fi23.KH.O34D
public import LeanEval.Ore.Sporadic.Fi23.KH.O34Y
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_C0_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_C4_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_H0_0_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_H0_1_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_H0_2_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_H0_3_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_1
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_2
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_3
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_4
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_5
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_6
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_7
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_8
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_9
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_10
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_11
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_12
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_13
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_14
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A0_15
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A1_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A1_1
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A1_2
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_1
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_2
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_3
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_4
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_5
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_6
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_7
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_8
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_9
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_10
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_11
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_12
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_13
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_14
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_15
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_16
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_17
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_18
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_19
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_20
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_21
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_22
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_23
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_24
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_25
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_26
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_27
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_28
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_29
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_30
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A2_31
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A3_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A4_0
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A4_1
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A4_2
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A4_3
public import LeanEval.Ore.Sporadic.Fi23.KH.O34_A5_0

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open CFSG.LeanEval.Ore.CertKitBig

theorem cent_orb34 : Nat.card (Subgroup.centralizer ({(⟨Fi23Tab.fast.path.perm (Wit.cs (34 : Fin 97)), Fi23Tab.fast.path.perm_mem _ (Wit.hvc (34 : Fin 97))⟩ : Gp)} : Set Gp)) ≤ Nprod (Asm.A (34 : Fin 97)) 0 6 := by
  have hY : ∀ i < 6, ∀ y ∈ oY34 i, Asm.chkY (Wit.cs (34 : Fin 97)) y i = true := by
    intro i hi y hy
    have := List.all_eq_true.1 oY_bool34 i (List.mem_range.2 hi)
    exact List.all_eq_true.1 this y hy
  have hF : ∀ i < 6, forestGo 31671 (oY34 i).length
      (fun j v => Fi23Tab.fast.path.ev ((oY34 i).getD j []) v) (oR34 i) (oF34 i) = true := by
    intro i hi
    exact List.all_eq_true.1 oF_bool34 i (List.mem_range.2 hi)
  have hRc : ∀ i < 6, ∀ r ∈ oRc34 i, Asm.RepOK (34 : Fin 97) i r := by
    intro i hi r hr
    interval_cases i
    · have hwin : ∀ p ∈ [(0, 1)], (((oRc34 0).drop p.1).take p.2).all (Asm.repBool (34 : Fin 97) 0) = true := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        · exact c34_0_0
      have hall := all_of_cover (oRc34 0) (Asm.repBool (34 : Fin 97) 0) [(0, 1)] (by decide +kernel) hwin
      exact Asm.repBool_sound (List.all_eq_true.1 hall r hr)
    · simp [oRc34] at hr
    · simp [oRc34] at hr
    · simp [oRc34] at hr
    · have hwin : ∀ p ∈ [(0, 6)], (((oRc34 4).drop p.1).take p.2).all (Asm.repBool (34 : Fin 97) 4) = true := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        · exact c34_4_0
      have hall := all_of_cover (oRc34 4) (Asm.repBool (34 : Fin 97) 4) [(0, 6)] (by decide +kernel) hwin
      exact Asm.repBool_sound (List.all_eq_true.1 hall r hr)
    · simp [oRc34] at hr
  have hRh : ∀ i < 6, ∀ r ∈ oRh34 i, Asm.RepOK (34 : Fin 97) i r := by
    intro i hi r hr
    interval_cases i
    · simp only [oRh34, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · refine Asm.repOK_of_subT (34 : Fin 97) 0 96 ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 4 0 [] (Asm.repT 0 96) [(false, 1, 3236)] (by decide +kernel) ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 3 1 ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 96)) [(false, 1, 3236)] [(false, 2, 17241)] (by decide +kernel) ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 2 2 ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 96)) [(false, 1, 3236)]) [(false, 2, 17241)] [(false, 3, 276)] (by decide +kernel) ?_
        refine Cfg.subT_zero_of_cover (Asm.cfgK (34 : Fin 97)) 1 3 ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 96)) [(false, 1, 3236)]) [(false, 2, 17241)]) [(false, 3, 276)] [(0, 1260)] (by decide +kernel) ?_
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        · exact h34_0_0_0
      · refine Asm.repOK_of_subT (34 : Fin 97) 0 54 ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 4 0 [] (Asm.repT 0 54) [(false, 1, 631)] (by decide +kernel) ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 3 1 ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 54)) [(false, 1, 631)] [(false, 2, 19042)] (by decide +kernel) ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 2 2 ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 54)) [(false, 1, 631)]) [(false, 2, 19042)] [(false, 3, 4)] (by decide +kernel) ?_
        refine Cfg.subT_zero_of_cover (Asm.cfgK (34 : Fin 97)) 1 3 ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 54)) [(false, 1, 631)]) [(false, 2, 19042)]) [(false, 3, 4)] [(0, 1260)] (by decide +kernel) ?_
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        · exact h34_0_1_0
      · refine Asm.repOK_of_subT (34 : Fin 97) 0 398 ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 4 0 [] (Asm.repT 0 398) [(false, 1, 1013)] (by decide +kernel) ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 3 1 ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 398)) [(false, 1, 1013)] [(false, 2, 11269)] (by decide +kernel) ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 2 2 ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 398)) [(false, 1, 1013)]) [(false, 2, 11269)] [(false, 3, 176)] (by decide +kernel) ?_
        refine Cfg.subT_zero_of_cover (Asm.cfgK (34 : Fin 97)) 1 3 ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 398)) [(false, 1, 1013)]) [(false, 2, 11269)]) [(false, 3, 176)] [(0, 1260)] (by decide +kernel) ?_
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        · exact h34_0_2_0
      · refine Asm.repOK_of_subT (34 : Fin 97) 0 247 ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 4 0 [] (Asm.repT 0 247) [(false, 1, 2385)] (by decide +kernel) ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 3 1 ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 247)) [(false, 1, 2385)] [(false, 2, 13108)] (by decide +kernel) ?_
        refine Cfg.subT_zero_single (Asm.cfgK (34 : Fin 97)) 2 2 ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 247)) [(false, 1, 2385)]) [(false, 2, 13108)] [(false, 3, 216)] (by decide +kernel) ?_
        refine Cfg.subT_zero_of_cover (Asm.cfgK (34 : Fin 97)) 1 3 ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc ((Asm.cfgK (34 : Fin 97)).E.mc [] (Asm.repT 0 247)) [(false, 1, 2385)]) [(false, 2, 13108)]) [(false, 3, 216)] [(0, 1260)] (by decide +kernel) ?_
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        · exact h34_0_3_0
    · simp [oRh34] at hr
    · simp [oRh34] at hr
    · simp [oRh34] at hr
    · simp [oRh34] at hr
    · simp [oRh34] at hr
  have hR : ∀ i < 6, ∀ r ∈ oR34 i, Asm.RepOK (34 : Fin 97) i r := by
    intro i hi r hr
    rcases List.mem_append.1 hr with h | h
    · exact hRc i hi r h
    · exact hRh i hi r h
  have hA : ∀ i < 6, ∀ t ∈ forcedTs Fi23Tab.fast.path (Wit.cs (34 : Fin 97)) (Wit.frc (34 : Fin 97)) Fi23Tab.fast.pos i [],
      Fi23Tab.fast.path.ev t i ∈ Asm.A (34 : Fin 97) i ∨ (Asm.cfgK (34 : Fin 97)).condK i [] t = false ∨
        (Asm.cfgK (34 : Fin 97)).sub (6 - 1 - i) (i + 1) t = 0 ∨ Fi23Tab.fast.path.ev t i ∈ oR34 i ++ (oF34 i).map (fun e => e.1) := by
    intro i hi
    interval_cases i
    · refine Asm.hA_of_cover (34 : Fin 97) (Asm.A (34 : Fin 97) 0) (oV34 0) 0 [(0, 1999), (1999, 1999), (3998, 1999), (5997, 1999), (7996, 1999), (9995, 1999), (11994, 1999), (13993, 1999), (15992, 1999), (17991, 1999), (19990, 1999), (21989, 1999), (23988, 1999), (25987, 1999), (27986, 1999), (29985, 1686)] (by decide +kernel) ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact a34_0_0
      · exact a34_0_1
      · exact a34_0_2
      · exact a34_0_3
      · exact a34_0_4
      · exact a34_0_5
      · exact a34_0_6
      · exact a34_0_7
      · exact a34_0_8
      · exact a34_0_9
      · exact a34_0_10
      · exact a34_0_11
      · exact a34_0_12
      · exact a34_0_13
      · exact a34_0_14
      · exact a34_0_15
    · refine Asm.hA_of_cover (34 : Fin 97) (Asm.A (34 : Fin 97) 1) (oV34 1) 1 [(0, 1200), (1200, 1200), (2400, 1110)] (by decide +kernel) ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact a34_1_0
      · exact a34_1_1
      · exact a34_1_2
    · refine Asm.hA_of_cover (34 : Fin 97) (Asm.A (34 : Fin 97) 2) (oV34 2) 2 [(0, 799), (799, 799), (1598, 799), (2397, 799), (3196, 799), (3995, 799), (4794, 799), (5593, 799), (6392, 799), (7191, 799), (7990, 799), (8789, 799), (9588, 799), (10387, 799), (11186, 799), (11985, 799), (12784, 799), (13583, 799), (14382, 799), (15181, 799), (15980, 799), (16779, 799), (17578, 799), (18377, 799), (19176, 799), (19975, 799), (20774, 799), (21573, 799), (22372, 799), (23171, 799), (23970, 799), (24769, 575)] (by decide +kernel) ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact a34_2_0
      · exact a34_2_1
      · exact a34_2_2
      · exact a34_2_3
      · exact a34_2_4
      · exact a34_2_5
      · exact a34_2_6
      · exact a34_2_7
      · exact a34_2_8
      · exact a34_2_9
      · exact a34_2_10
      · exact a34_2_11
      · exact a34_2_12
      · exact a34_2_13
      · exact a34_2_14
      · exact a34_2_15
      · exact a34_2_16
      · exact a34_2_17
      · exact a34_2_18
      · exact a34_2_19
      · exact a34_2_20
      · exact a34_2_21
      · exact a34_2_22
      · exact a34_2_23
      · exact a34_2_24
      · exact a34_2_25
      · exact a34_2_26
      · exact a34_2_27
      · exact a34_2_28
      · exact a34_2_29
      · exact a34_2_30
      · exact a34_2_31
    · refine Asm.hA_of_cover (34 : Fin 97) (Asm.A (34 : Fin 97) 3) (oV34 3) 3 [(0, 288)] (by decide +kernel) ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      · exact a34_3_0
    · refine Asm.hA_of_cover (34 : Fin 97) (Asm.A (34 : Fin 97) 4) (oV34 4) 4 [(0, 342), (342, 342), (684, 342), (1026, 234)] (by decide +kernel) ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact a34_4_0
      · exact a34_4_1
      · exact a34_4_2
      · exact a34_4_3
    · refine Asm.hA_of_cover (34 : Fin 97) (Asm.A (34 : Fin 97) 5) (oV34 5) 5 [(0, 4)] (by decide +kernel) ?_
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl
      · exact a34_5_0
  exact Asm.cent_le_of_orb (34 : Fin 97) (Asm.A (34 : Fin 97)) oR34 oF34 oY34 hY hF hR hA

end CFSG.LeanEval.Ore.Fi23S
