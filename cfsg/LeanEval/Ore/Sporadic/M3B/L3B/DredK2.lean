module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2K
public import LeanEval.Ore.Sporadic.M3B.L3B.DredCD4
public import LeanEval.Ore.Sporadic.M3B.L3B.DredGenH
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2O0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2O1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2O2
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2O3
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2O4
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2T0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2T1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2T2
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2T3
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2T4
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC2T5
public import LeanEval.Ore.Sporadic.M3B.L3B.DredReps

/-! # `Dred` leaf, `k = 2`: assembly of the chunked certificate -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem hO2 : ∀ n < 2560, TreeStep (stepOC gcH giH) wHd.length (eltAt tabO2) (dg po2) (dg lo2) (n) ∧ PermStep 2560 (eltAt tabO2) (dg mo2) (n) :=
  forall_of_chunks (C := 512) (K := 5) (by norm_num)
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      exacts [chkO2_0, chkO2_1, chkO2_2, chkO2_3, chkO2_4])

theorem hT2 : ∀ n < 2592, TreeStep (stepKC gk2) wK2.length (eltAt tabK2) (dg pk2) (dg lk2) (n) ∧ PermStep 2592 (eltAt tabK2) (dg mk2) (n) ∧
      TabStepL 2 2592 (eltAt tabK2) (dg cj2) (dg ri2) cY1 cD4 (n) :=
  forall_of_chunks (C := 512) (K := 6) (by norm_num)
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [chkT2_0, chkT2_1, chkT2_2, chkT2_3, chkT2_4, chkT2_5])

/-- **`exists_conj_repD` for `k = 2`.** -/
theorem dred_k2 : ∀ D ∈ rhoH0.range, D * repA 2 = repA 2 * D → ∀ e : ℕ, D ^ 2 ^ e = 1 →
    D ^ 2 ^ (e - 1) = y1 → D ≠ 1 →
    ∃ c ∈ rhoH0.range, c * repA 2 = repA 2 * c ∧
      ∃ i < 5, kOf i = 2 ∧ c * D * c⁻¹ = repD i := by
  have htab : ∀ n < 2592, TabStep 2 2592 (eltAt tabK2) (dg cj2) (dg ri2) n := by
    intro n hn
    have h := (hT2 n hn).2.2
    rw [← cY1_ok, ← cD4_ok] at h
    exact tabStep_of_L h
  exact dred_of_cert repsOk 2 wA2 (by unfold repA; rfl) (by decide +kernel) wHd wK2 (gc := gcH)
    (gi := giH) (gk := gk2) genH_ok genK2_ok
    (E1 := eltAt tabO2) (par1 := dg po2) (lab1 := dg lo2) (perm1 := dg mo2)
    (E2 := eltAt tabK2) (par2 := dg pk2) (lab2 := dg lk2) (perm2 := dg mk2)
    (cj := dg cj2) (ri := dg ri2) (N1 := 2560) (N2 := 2592)
    (treeChk_of rootO2 hO2)
    (treeChk_of rootK2 (fun n hn => ⟨(hT2 n hn).1, (hT2 n hn).2.1⟩))
    (by norm_num) (by norm_num) htab

end CFSG.LeanEval.Ore.M
