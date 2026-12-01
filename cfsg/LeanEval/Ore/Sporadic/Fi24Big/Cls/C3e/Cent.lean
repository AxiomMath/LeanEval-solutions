module

public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_0_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_0_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_0_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_0_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_0_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_0_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_0_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_0_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_0_8
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_0_9
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_1_0
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_1_1
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_1_2
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_1_3
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_1_4
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_1_5
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_1_6
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.LayAgg_1_7
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.RepsAgg
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.CumData
public import LeanEval.Ore.Sporadic.Fi24Big.Cls.C3e.Det
public import LeanEval.Ore.Sporadic.Fi24Big.ClsFinal

public section

namespace CFSG.LeanEval.Ore.Fi24S

open CFSG.LeanEval.Ore.CertKitBig

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi24 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Perm CFSG.Perm.Native CFSG.Sporadic.Fi24.Native CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Sylow CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Fi24Three _root_.Timmesfeld.Fi24Cl CFSG.KC.Fi24FixP CFSG.KD.Fi24Base CFSG.KC.Fi24NetPt

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] def C3e_Ls (i d : ℕ) : List (ℕ × ℕ) := match i, d with | 0, 0 => C3e_Ls_0_0 | 0, 1 => C3e_Ls_0_1 | 0, 2 => C3e_Ls_0_2 | 0, 3 => C3e_Ls_0_3 | 0, 4 => C3e_Ls_0_4 | 0, 5 => C3e_Ls_0_5 | 0, 6 => C3e_Ls_0_6 | 0, 7 => C3e_Ls_0_7 | 0, 8 => C3e_Ls_0_8 | 0, 9 => C3e_Ls_0_9 | 1, 0 => C3e_Ls_1_0 | 1, 1 => C3e_Ls_1_1 | 1, 2 => C3e_Ls_1_2 | 1, 3 => C3e_Ls_1_3 | 1, 4 => C3e_Ls_1_4 | 1, 5 => C3e_Ls_1_5 | 1, 6 => C3e_Ls_1_6 | 1, 7 => C3e_Ls_1_7 | _, _ => []

theorem C3e_hr : ∀ l ∈ C3e_rw, l < 26 := by decide +kernel
theorem C3e_hW : C3e_rw = [] ++ C3e_rw ++ invW [] := by decide +kernel
theorem C3e_hb : ∀ j < 6, (Fi24Tables.pathR fi24_checks).ev C3e_cs j =
    piF (evS (([] : List ℕ) ++ C3e_rw ++ invW []).reverse cb[j]!) := by
  intro j hj; interval_cases j <;> decide +kernel
theorem C3e_hhb : ∀ j < 2, (∀ l ∈ C3e_hbs.getD j [], l < 26) ∧ evW (C3e_hbs.getD j []) 0 = cb[j]! := by
  intro j hj; interval_cases j <;> constructor <;> decide +kernel
theorem C3e_hY : ∀ i < 2, ∀ y ∈ C3e_Ys i, chkY C3e_cs y i = true := by
  intro i hi y hy
  interval_cases i
  · exact List.all_eq_true.1 (by decide +kernel : (C3e_Ys 0).all (fun y => chkY C3e_cs y 0) = true) y hy
  · exact List.all_eq_true.1 (by decide +kernel : (C3e_Ys 1).all (fun y => chkY C3e_cs y 1) = true) y hy
theorem C3e_h0 : ∀ i < 2, C3e_Cum i 0 = bitsOf (C3e_R i) := by
  intro i hi; interval_cases i <;> decide +kernel
theorem C3e_hstep : ∀ i < 2, ∀ d < C3e_D i,
    layerGo 306936 (C3e_Ys i).length (fun j v => (Fi24Tables.pathR fi24_checks).ev ((C3e_Ys i).getD j []) v)
      (C3e_Cum i d) (C3e_Ls i d) = true ∧
    C3e_Cum i (d + 1) = C3e_Cum i d ||| bitsOf ((C3e_Ls i d).map Prod.fst) := by
  intro i hi d hd
  interval_cases i
  · simp only [C3e_D] at hd
    interval_cases d
    · exact ⟨C3e_layer_0_0, by decide +kernel⟩
    · exact ⟨C3e_layer_0_1, by decide +kernel⟩
    · exact ⟨C3e_layer_0_2, by decide +kernel⟩
    · exact ⟨C3e_layer_0_3, by decide +kernel⟩
    · exact ⟨C3e_layer_0_4, by decide +kernel⟩
    · exact ⟨C3e_layer_0_5, by decide +kernel⟩
    · exact ⟨C3e_layer_0_6, by decide +kernel⟩
    · exact ⟨C3e_layer_0_7, by decide +kernel⟩
    · exact ⟨C3e_layer_0_8, by decide +kernel⟩
    · exact ⟨C3e_layer_0_9, by decide +kernel⟩
  · simp only [C3e_D] at hd
    interval_cases d
    · exact ⟨C3e_layer_1_0, by decide +kernel⟩
    · exact ⟨C3e_layer_1_1, by decide +kernel⟩
    · exact ⟨C3e_layer_1_2, by decide +kernel⟩
    · exact ⟨C3e_layer_1_3, by decide +kernel⟩
    · exact ⟨C3e_layer_1_4, by decide +kernel⟩
    · exact ⟨C3e_layer_1_5, by decide +kernel⟩
    · exact ⟨C3e_layer_1_6, by decide +kernel⟩
    · exact ⟨C3e_layer_1_7, by decide +kernel⟩

theorem C3e_hcov : ∀ i < 2, relabelBits (survBits C3e_rw C3e_hbs 3 i) &&&
    (C3e_Ab i ||| C3e_Cum i (C3e_D i)) = relabelBits (survBits C3e_rw C3e_hbs 3 i) := by
  intro i hi; interval_cases i <;> decide +kernel

theorem C3e_hRn : ∀ i < 2, ∀ r ∈ C3e_R i,
    ¬ Live (GpR fi24T.π) ((Fi24Tables.pathR fi24_checks).perm C3e_cs) i r := by
  intro i hi r hr
  interval_cases i
  · simp only [C3e_R, List.mem_append] at hr
    rcases hr with hr | hr
    · exact hRn_of_group C3e_hv (by norm_num) (C3e_hQi 0) (C3e_base_ok 0 0 (by norm_num) (by decide)).1
        (C3e_base_ok 0 0 (by norm_num) (by decide)).2 _ C3e_Rall_0_0 r hr
    · simp [C3e_Rres] at hr
  · simp only [C3e_R, List.mem_append, List.append_assoc] at hr
    rcases hr with hr | hr | hr
    · exact hRn_of_group C3e_hv (by norm_num) (C3e_hQi 1) (C3e_base_ok 1 0 (by norm_num) (by decide)).1
        (C3e_base_ok 1 0 (by norm_num) (by decide)).2 _ C3e_Rall_1_0 r hr
    · exact hRn_of_group C3e_hv (by norm_num) (C3e_hQi 1) (C3e_base_ok 1 1 (by norm_num) (by decide)).1
        (C3e_base_ok 1 1 (by norm_num) (by decide)).2 _ C3e_Rall_1_1 r hr
    · simp only [C3e_Rres, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact C3e_sift42
      · exact C3e_mis831
      · exact C3e_mis5435

/-- **`|C_J(g)| ≤ 157248 · 243` for the class 3e representative.** -/
theorem C3e_cent : Nat.card (Subgroup.centralizer ({wordElt C3e_rw} : Set J)) ≤ 38211264 := by
  have h := cent_two_level C3e_rw C3e_rw C3e_hr C3e_hW C3e_hv C3e_hb C3e_hbs C3e_hhb C3e_cset2
    C3e_Ab C3e_R C3e_Ys C3e_Cum C3e_Ls C3e_D C3e_hY C3e_hRn C3e_h0 C3e_hstep C3e_hcov
  have hl : (bitsList (C3e_Ab 0)).length * (bitsList (C3e_Ab 1)).length = 38211264 := by decide +kernel
  omega

end CFSG.LeanEval.Ore.Fi24S
