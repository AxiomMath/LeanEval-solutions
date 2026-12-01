module

public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0K
public import LeanEval.Ore.Sporadic.M3B.L3B.DredCD4
public import LeanEval.Ore.Sporadic.M3B.L3B.DredGenH
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O2
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O3
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O4
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O5
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O6
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O7
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O8
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O9
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O10
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O11
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O12
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O13
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0O14
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0T0
public import LeanEval.Ore.Sporadic.M3B.L3B.DredC0T1
public import LeanEval.Ore.Sporadic.M3B.L3B.DredReps

/-! # `Dred` leaf, `k = 0`: assembly of the chunked certificate -/

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 0 -- kernel `decide` certificate

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open CFSG.LeanEval.Ore.M3B.N3

theorem hO0 : ∀ n < 7680, TreeStep (stepOC gcH giH) wHd.length (eltAt tabO0) (dg po0) (dg lo0) (n) ∧ PermStep 7680 (eltAt tabO0) (dg mo0) (n) :=
  forall_of_chunks (C := 512) (K := 15) (by norm_num)
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [chkO0_0, chkO0_1, chkO0_2, chkO0_3, chkO0_4, chkO0_5, chkO0_6, chkO0_7, chkO0_8, chkO0_9, chkO0_10, chkO0_11, chkO0_12, chkO0_13, chkO0_14])

theorem hT0 : ∀ n < 864, TreeStep (stepKC gk0) wK0.length (eltAt tabK0) (dg pk0) (dg lk0) (n) ∧ PermStep 864 (eltAt tabK0) (dg mk0) (n) ∧
      TabStepL 0 864 (eltAt tabK0) (dg cj0) (dg ri0) cY1 cD4 (n) :=
  forall_of_chunks (C := 512) (K := 2) (by norm_num)
    (fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      exacts [chkT0_0, chkT0_1])

/-- **`exists_conj_repD` for `k = 0`.** -/
theorem dred_k0 : ∀ D ∈ rhoH0.range, D * repA 0 = repA 0 * D → ∀ e : ℕ, D ^ 2 ^ e = 1 →
    D ^ 2 ^ (e - 1) = y1 → D ≠ 1 →
    ∃ c ∈ rhoH0.range, c * repA 0 = repA 0 * c ∧
      ∃ i < 5, kOf i = 0 ∧ c * D * c⁻¹ = repD i := by
  have htab : ∀ n < 864, TabStep 0 864 (eltAt tabK0) (dg cj0) (dg ri0) n := by
    intro n hn
    have h := (hT0 n hn).2.2
    rw [← cY1_ok, ← cD4_ok] at h
    exact tabStep_of_L h
  exact dred_of_cert repsOk 0 wA0 (by unfold repA; rfl) (by decide +kernel) wHd wK0 (gc := gcH)
    (gi := giH) (gk := gk0) genH_ok genK0_ok
    (E1 := eltAt tabO0) (par1 := dg po0) (lab1 := dg lo0) (perm1 := dg mo0)
    (E2 := eltAt tabK0) (par2 := dg pk0) (lab2 := dg lk0) (perm2 := dg mk0)
    (cj := dg cj0) (ri := dg ri0) (N1 := 7680) (N2 := 864)
    (treeChk_of rootO0 hO0)
    (treeChk_of rootK0 (fun n hn => ⟨(hT0 n hn).1, (hT0 n hn).2.1⟩))
    (by norm_num) (by norm_num) htab

end CFSG.LeanEval.Ore.M
