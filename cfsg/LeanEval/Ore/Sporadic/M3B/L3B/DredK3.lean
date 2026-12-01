module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3K
public import LeanEval.Ore.Sporadic.M3B.L3B.DredCD4
public import LeanEval.Ore.Sporadic.M3B.L3B.DredGenH
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3O0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3O1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3O2
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3O3
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3O4
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3T0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3T1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3T2
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3T3
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3T4
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC3T5
public import LeanEval.Ore.Sporadic.M3B.L3B.DredReps

/-! # `Dred` leaf, `k = 3`: assembly of the chunked certificate -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem hO3 : ∀ n < 2560, TreeStep (stepOC gcH giH) wHd.length (eltAt tabO3) (dg po3) (dg lo3) (n) ∧ PermStep 2560 (eltAt tabO3) (dg mo3) (n) :=
  forall_of_chunks (C := 512) (K := 5) (by norm_num)
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      exacts [chkO3_0, chkO3_1, chkO3_2, chkO3_3, chkO3_4])

theorem hT3 : ∀ n < 2592, TreeStep (stepKC gk3) wK3.length (eltAt tabK3) (dg pk3) (dg lk3) (n) ∧ PermStep 2592 (eltAt tabK3) (dg mk3) (n) ∧
      TabStepL 3 2592 (eltAt tabK3) (dg cj3) (dg ri3) cY1 cD4 (n) :=
  forall_of_chunks (C := 512) (K := 6) (by norm_num)
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [chkT3_0, chkT3_1, chkT3_2, chkT3_3, chkT3_4, chkT3_5])

/-- **`exists_conj_repD` for `k = 3`.** -/
theorem dred_k3 : ∀ D ∈ rhoH0.range, D * repA 3 = repA 3 * D → ∀ e : ℕ, D ^ 2 ^ e = 1 →
    D ^ 2 ^ (e - 1) = y1 → D ≠ 1 →
    ∃ c ∈ rhoH0.range, c * repA 3 = repA 3 * c ∧
      ∃ i < 5, kOf i = 3 ∧ c * D * c⁻¹ = repD i := by
  have htab : ∀ n < 2592, TabStep 3 2592 (eltAt tabK3) (dg cj3) (dg ri3) n := by
    intro n hn
    have h := (hT3 n hn).2.2
    rw [← cY1_ok, ← cD4_ok] at h
    exact tabStep_of_L h
  exact dred_of_cert repsOk 3 wA3 (by unfold repA; rfl) (by decide +kernel) wHd wK3 (gc := gcH)
    (gi := giH) (gk := gk3) genH_ok genK3_ok
    (E1 := eltAt tabO3) (par1 := dg po3) (lab1 := dg lo3) (perm1 := dg mo3)
    (E2 := eltAt tabK3) (par2 := dg pk3) (lab2 := dg lk3) (perm2 := dg mk3)
    (cj := dg cj3) (ri := dg ri3) (N1 := 2560) (N2 := 2592)
    (treeChk_of rootO3 hO3)
    (treeChk_of rootK3 (fun n hn => ⟨(hT3 n hn).1, (hT3 n hn).2.1⟩))
    (by norm_num) (by norm_num) htab

end CFSG.LeanEval.Ore.M
