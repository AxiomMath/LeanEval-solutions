module

public import LeanEval.Ore.Sporadic.ThM.NcXW
public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_0
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_1
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_2
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_3
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_4
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_5
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_6
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_7
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_8
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_9
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_10
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_11
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_12
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_13
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_14
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_15
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_16
public import LeanEval.Ore.Sporadic.ThM.NcXF_c12a_c12b_17
import all Certificates.Kernel.Th.Max3
import all CFSG.Certificates.Kernel.Th.S.Data.M3_const
import all CFSG.Certificates.Kernel.Th.S.Data.Seed_const
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_Sel
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_const
import Certificates.Kernel.Th.Append

/-!
# Th, Ore: non-conjugacy of the classes `c12a and c12b`

Assembles the chunked kernel facts (`NcXF_c12a_c12b_*`) into `¬ IsConj` of the two class representatives in `J` (ATLAS of Finite Groups).
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.KC.Th.Expr CertificateChecks.KernelTh
  CFSG.KC.Th CFSG.KC.Th.Spec CFSG.LeanEval.Ore.ThD

@[expose] def m0_c12a_c12b : Equiv.Perm (Fin 9) := (([[3, 7], [5, 8]] : List (List (Fin 9))).map List.formPerm).prod
@[expose] def cs_c12a_c12b : List (Equiv.Perm (Fin 9)) := [(([] : List (List (Fin 9))).map List.formPerm).prod, (([[4, 5, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[4, 8, 5]] : List (List (Fin 9))).map List.formPerm).prod, (([[2, 6]] : List (List (Fin 9))).map List.formPerm).prod, (([[2, 6], [4, 5, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[2, 6], [4, 8, 5]] : List (List (Fin 9))).map List.formPerm).prod, (([[1, 4], [3, 5], [7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[1, 4, 3, 5, 7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[1, 4, 7, 8, 3, 5]] : List (List (Fin 9))).map List.formPerm).prod, (([[1, 4], [2, 6], [3, 5], [7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[1, 4, 3, 5, 7, 8], [2, 6]] : List (List (Fin 9))).map List.formPerm).prod, (([[1, 4, 7, 8, 3, 5], [2, 6]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2], [4, 5, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2], [4, 8, 5]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2, 6]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2, 6], [4, 5, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2, 6], [4, 8, 5]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2], [1, 4], [3, 5], [7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2], [1, 4, 3, 5, 7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2], [1, 4, 7, 8, 3, 5]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2, 6], [1, 4], [3, 5], [7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2, 6], [1, 4, 3, 5, 7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 2, 6], [1, 4, 7, 8, 3, 5]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6, 2]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6, 2], [4, 5, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6, 2], [4, 8, 5]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6], [4, 5, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6], [4, 8, 5]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6, 2], [1, 4], [3, 5], [7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6, 2], [1, 4, 3, 5, 7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6, 2], [1, 4, 7, 8, 3, 5]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6], [1, 4], [3, 5], [7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6], [1, 4, 3, 5, 7, 8]] : List (List (Fin 9))).map List.formPerm).prod, (([[0, 6], [1, 4, 7, 8, 3, 5]] : List (List (Fin 9))).map List.formPerm).prod]
@[expose] def Lws_c12a_c12b : List (List Gen) := [Lw_c12a_c12b_0, Lw_c12a_c12b_1, Lw_c12a_c12b_2, Lw_c12a_c12b_3, Lw_c12a_c12b_4, Lw_c12a_c12b_5, Lw_c12a_c12b_6, Lw_c12a_c12b_7, Lw_c12a_c12b_8, Lw_c12a_c12b_9, Lw_c12a_c12b_10, Lw_c12a_c12b_11, Lw_c12a_c12b_12, Lw_c12a_c12b_13, Lw_c12a_c12b_14, Lw_c12a_c12b_15, Lw_c12a_c12b_16, Lw_c12a_c12b_17]

abbrev sg_c12a_c12b : Equiv.Perm (Fin 9) := (lsn_c12a.map List.formPerm).prod

theorem h1_c12a_c12b : ∀ l ∈ lsn_c12a, l.Nodup ∧ 2 ≤ l.length := by decide
theorem h2_c12a_c12b : (lsn_c12a.map List.formPerm).Pairwise Equiv.Perm.Disjoint := by decide
theorem h3_c12a_c12b : Nat.factorial (Fintype.card (Fin 9) - (lsn_c12a.map List.length).sum) * (lsn_c12a.map List.length).prod *
      ∏ n ∈ (lsn_c12a.map List.length).toFinset, Nat.factorial ((lsn_c12a.map List.length).count n) = 108 := by decide +kernel
theorem h4_c12a_c12b : (Wn_c12a.map (Gen.eval aPerm bPerm)).prod = (lsn_c12a.map List.formPerm).prod := by decide +kernel
theorem h5_c12a_c12b : (Wn_c12b.map (Gen.eval aPerm bPerm)).prod = (lsn_c12b.map List.formPerm).prod := by decide +kernel
theorem h6_c12a_c12b : (lsn_c12a.map List.formPerm).prod ∈ alternatingGroup (Fin 9) :=
  Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)
theorem h7_c12a_c12b : m0_c12a_c12b * (lsn_c12a.map List.formPerm).prod * m0_c12a_c12b⁻¹ = (lsn_c12b.map List.formPerm).prod := by decide +kernel
theorem h8_c12a_c12b : (cs_c12a_c12b.all fun c => decide (c * (lsn_c12a.map List.formPerm).prod =
      (lsn_c12a.map List.formPerm).prod * c)) = true := by decide +kernel
theorem h9_c12a_c12b : (cosetList (lsn_c12a.map List.formPerm).prod 3 cs_c12a_c12b).Nodup := by decide +kernel
theorem h10_c12a_c12b : 108 ≤ (cosetList (lsn_c12a.map List.formPerm).prod 3 cs_c12a_c12b).length := by decide +kernel
theorem h11_c12a_c12b : (cs_c12a_c12b.all fun c => !decide (Equiv.Perm.sign (m0_c12a_c12b * c) = 1) ||
      Lws_c12a_c12b.any fun Lw => decide ((Lw.map (Gen.eval aPerm bPerm)).prod = m0_c12a_c12b * c)) = true := by decide +kernel
theorem h12_c12a_c12b : ∀ Lw ∈ Lws_c12a_c12b, ∀ k : Fin 512,
      nfAt k * wordProd Lw * wordProd Wn_c12a ≠ wordProd Wn_c12b * (nfAt k * wordProd Lw) := by
  (intro Lw hLw k; simp only [Lws_c12a_c12b, List.mem_cons, List.mem_nil_iff, or_false] at hLw; rcases hLw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl; exacts [hne_of_facts facts_nc_c12a_c12b_0 k, hne_of_facts facts_nc_c12a_c12b_1 k, hne_of_facts facts_nc_c12a_c12b_2 k, hne_of_facts facts_nc_c12a_c12b_3 k, hne_of_facts facts_nc_c12a_c12b_4 k, hne_of_facts facts_nc_c12a_c12b_5 k, hne_of_facts facts_nc_c12a_c12b_6 k, hne_of_facts facts_nc_c12a_c12b_7 k, hne_of_facts facts_nc_c12a_c12b_8 k, hne_of_facts facts_nc_c12a_c12b_9 k, hne_of_facts facts_nc_c12a_c12b_10 k, hne_of_facts facts_nc_c12a_c12b_11 k, hne_of_facts facts_nc_c12a_c12b_12 k, hne_of_facts facts_nc_c12a_c12b_13 k, hne_of_facts facts_nc_c12a_c12b_14 k, hne_of_facts facts_nc_c12a_c12b_15 k, hne_of_facts facts_nc_c12a_c12b_16 k, hne_of_facts facts_nc_c12a_c12b_17 k])

theorem ncx_c12a_c12b : ¬ IsConj (wordProd Wn_c12a) (wordProd Wn_c12b) :=
  nc_pair_gen Wn_c12a Wn_c12b 6 powz_c12a powz_c12b lsn_c12a lsn_c12b 108
    h1_c12a_c12b h2_c12a_c12b h3_c12a_c12b h4_c12a_c12b h5_c12a_c12b h6_c12a_c12b m0_c12a_c12b h7_c12a_c12b 3 cs_c12a_c12b
    h8_c12a_c12b h9_c12a_c12b h10_c12a_c12b Lws_c12a_c12b h11_c12a_c12b h12_c12a_c12b

end CFSG.LeanEval.Ore.ThM
