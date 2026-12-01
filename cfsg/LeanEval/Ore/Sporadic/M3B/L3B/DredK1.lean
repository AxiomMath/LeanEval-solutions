module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1K
public import LeanEval.Ore.Sporadic.M3B.L3B.DredCD4
public import LeanEval.Ore.Sporadic.M3B.L3B.DredGenH
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1O0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1O1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T2
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T3
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T4
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T5
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T6
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T7
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T8
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T9
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T10
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T11
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T12
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC1T13
public import LeanEval.Ore.Sporadic.M3B.L3B.DredReps

/-! # `Dred` leaf, `k = 1`: assembly of the chunked certificate -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem hO1 : ∀ n < 960, TreeStep (stepOC gcH giH) wHd.length (eltAt tabO1) (dg po1) (dg lo1) (n) ∧ PermStep 960 (eltAt tabO1) (dg mo1) (n) :=
  forall_of_chunks (C := 512) (K := 2) (by norm_num)
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      exacts [chkO1_0, chkO1_1])

theorem hT1 : ∀ n < 6912, TreeStep (stepKC gk1) wK1.length (eltAt tabK1) (dg pk1) (dg lk1) (n) ∧ PermStep 6912 (eltAt tabK1) (dg mk1) (n) ∧
      TabStepL 1 6912 (eltAt tabK1) (dg cj1) (dg ri1) cY1 cD4 (n) :=
  forall_of_chunks (C := 512) (K := 14) (by norm_num)
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [chkT1_0, chkT1_1, chkT1_2, chkT1_3, chkT1_4, chkT1_5, chkT1_6, chkT1_7, chkT1_8, chkT1_9, chkT1_10, chkT1_11, chkT1_12, chkT1_13])

/-- **`exists_conj_repD` for `k = 1`.** -/
theorem dred_k1 : ∀ D ∈ rhoH0.range, D * repA 1 = repA 1 * D → ∀ e : ℕ, D ^ 2 ^ e = 1 →
    D ^ 2 ^ (e - 1) = y1 → D ≠ 1 →
    ∃ c ∈ rhoH0.range, c * repA 1 = repA 1 * c ∧
      ∃ i < 5, kOf i = 1 ∧ c * D * c⁻¹ = repD i := by
  have htab : ∀ n < 6912, TabStep 1 6912 (eltAt tabK1) (dg cj1) (dg ri1) n := by
    intro n hn
    have h := (hT1 n hn).2.2
    rw [← cY1_ok, ← cD4_ok] at h
    exact tabStep_of_L h
  exact dred_of_cert repsOk 1 wA1 (by unfold repA; rfl) (by decide +kernel) wHd wK1 (gc := gcH)
    (gi := giH) (gk := gk1) genH_ok genK1_ok
    (E1 := eltAt tabO1) (par1 := dg po1) (lab1 := dg lo1) (perm1 := dg mo1)
    (E2 := eltAt tabK1) (par2 := dg pk1) (lab2 := dg lk1) (perm2 := dg mk1)
    (cj := dg cj1) (ri := dg ri1) (N1 := 960) (N2 := 6912)
    (treeChk_of rootO1 hO1)
    (treeChk_of rootK1 (fun n hn => ⟨(hT1 n hn).1, (hT1 n hn).2.1⟩))
    (by norm_num) (by norm_num) htab

end CFSG.LeanEval.Ore.M
