module

public import LeanEval.Ore.Sporadic.ThM.NcXW
public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.ThM.NcXF_c36b_c36c_0
import all Certificates.Kernel.Th.Max3
import all CFSG.Certificates.Kernel.Th.S.Data.M3_const
import all CFSG.Certificates.Kernel.Th.S.Data.Seed_const
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_Sel
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_const
import Certificates.Kernel.Th.Append

/-!
# Th, Ore: non-conjugacy of the classes `c36b and c36c`

Assembles the chunked kernel facts (`NcXF_c36b_c36c_*`) into `¬ IsConj` of the two class representatives in `J` (ATLAS of Finite Groups).
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.KC.Th.Expr CertificateChecks.KernelTh
  CFSG.KC.Th CFSG.KC.Th.Spec CFSG.LeanEval.Ore.ThD

@[expose] def m0_c36b_c36c : Equiv.Perm (Fin 9) := (([[1, 6], [2, 3], [4, 8], [5, 7]] : List (List (Fin 9))).map List.formPerm).prod
@[expose] def cs_c36b_c36c : List (Equiv.Perm (Fin 9)) := [(([] : List (List (Fin 9))).map List.formPerm).prod]
@[expose] def Lws_c36b_c36c : List (List Gen) := [Lw_c36b_c36c_0]

abbrev sg_c36b_c36c : Equiv.Perm (Fin 9) := (lsn_c36b.map List.formPerm).prod

theorem h1_c36b_c36c : ∀ l ∈ lsn_c36b, l.Nodup ∧ 2 ≤ l.length := by decide
theorem h2_c36b_c36c : (lsn_c36b.map List.formPerm).Pairwise Equiv.Perm.Disjoint := by decide
theorem h3_c36b_c36c : Nat.factorial (Fintype.card (Fin 9) - (lsn_c36b.map List.length).sum) * (lsn_c36b.map List.length).prod *
      ∏ n ∈ (lsn_c36b.map List.length).toFinset, Nat.factorial ((lsn_c36b.map List.length).count n) = 9 := by decide +kernel
theorem h4_c36b_c36c : (Wn_c36b.map (Gen.eval aPerm bPerm)).prod = (lsn_c36b.map List.formPerm).prod := by decide +kernel
theorem h5_c36b_c36c : (Wn_c36c.map (Gen.eval aPerm bPerm)).prod = (lsn_c36c.map List.formPerm).prod := by decide +kernel
theorem h6_c36b_c36c : (lsn_c36b.map List.formPerm).prod ∈ alternatingGroup (Fin 9) :=
  Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)
theorem h7_c36b_c36c : m0_c36b_c36c * (lsn_c36b.map List.formPerm).prod * m0_c36b_c36c⁻¹ = (lsn_c36c.map List.formPerm).prod := by decide +kernel
theorem h8_c36b_c36c : (cs_c36b_c36c.all fun c => decide (c * (lsn_c36b.map List.formPerm).prod =
      (lsn_c36b.map List.formPerm).prod * c)) = true := by decide +kernel
theorem h9_c36b_c36c : (cosetList (lsn_c36b.map List.formPerm).prod 9 cs_c36b_c36c).Nodup := by decide +kernel
theorem h10_c36b_c36c : 9 ≤ (cosetList (lsn_c36b.map List.formPerm).prod 9 cs_c36b_c36c).length := by decide +kernel
theorem h11_c36b_c36c : (cs_c36b_c36c.all fun c => !decide (Equiv.Perm.sign (m0_c36b_c36c * c) = 1) ||
      Lws_c36b_c36c.any fun Lw => decide ((Lw.map (Gen.eval aPerm bPerm)).prod = m0_c36b_c36c * c)) = true := by decide +kernel
theorem h12_c36b_c36c : ∀ Lw ∈ Lws_c36b_c36c, ∀ k : Fin 512,
      nfAt k * wordProd Lw * wordProd Wn_c36b ≠ wordProd Wn_c36c * (nfAt k * wordProd Lw) := by
  (intro Lw hLw k; simp only [Lws_c36b_c36c, List.mem_cons, List.mem_nil_iff, or_false] at hLw; rcases hLw with rfl; exacts [hne_of_facts facts_nc_c36b_c36c_0 k])

theorem ncx_c36b_c36c : ¬ IsConj (wordProd Wn_c36b) (wordProd Wn_c36c) :=
  nc_pair_gen Wn_c36b Wn_c36c 18 powz_c36b powz_c36c lsn_c36b lsn_c36c 9
    h1_c36b_c36c h2_c36b_c36c h3_c36b_c36c h4_c36b_c36c h5_c36b_c36c h6_c36b_c36c m0_c36b_c36c h7_c36b_c36c 9 cs_c36b_c36c
    h8_c36b_c36c h9_c36b_c36c h10_c36b_c36c Lws_c36b_c36c h11_c36b_c36c h12_c36b_c36c

end CFSG.LeanEval.Ore.ThM
