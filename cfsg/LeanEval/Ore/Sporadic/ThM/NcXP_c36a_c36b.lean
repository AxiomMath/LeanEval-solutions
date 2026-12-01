module

public import LeanEval.Ore.Sporadic.ThM.NcXW
public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
public import LeanEval.Ore.Sporadic.ThM.NcXF_c36a_c36b_0
import all Certificates.Kernel.Th.Max3
import all CFSG.Certificates.Kernel.Th.S.Data.M3_const
import all CFSG.Certificates.Kernel.Th.S.Data.Seed_const
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_Sel
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_const
import Certificates.Kernel.Th.Append

/-!
# Th, Ore: non-conjugacy of the classes `c36a and c36b`

Assembles the chunked kernel facts (`NcXF_c36a_c36b_*`) into `¬ IsConj` of the two class representatives in `J` (ATLAS of Finite Groups).
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.KC.Th.Expr CertificateChecks.KernelTh
  CFSG.KC.Th CFSG.KC.Th.Spec CFSG.LeanEval.Ore.ThD

@[expose] def m0_c36a_c36b : Equiv.Perm (Fin 9) := (([[1, 5, 6, 7, 3, 4, 8]] : List (List (Fin 9))).map List.formPerm).prod
@[expose] def cs_c36a_c36b : List (Equiv.Perm (Fin 9)) := [(([] : List (List (Fin 9))).map List.formPerm).prod]
@[expose] def Lws_c36a_c36b : List (List Gen) := [Lw_c36a_c36b_0]

abbrev sg_c36a_c36b : Equiv.Perm (Fin 9) := (lsn_c36a.map List.formPerm).prod

theorem h1_c36a_c36b : ∀ l ∈ lsn_c36a, l.Nodup ∧ 2 ≤ l.length := by decide
theorem h2_c36a_c36b : (lsn_c36a.map List.formPerm).Pairwise Equiv.Perm.Disjoint := by decide
theorem h3_c36a_c36b : Nat.factorial (Fintype.card (Fin 9) - (lsn_c36a.map List.length).sum) * (lsn_c36a.map List.length).prod *
      ∏ n ∈ (lsn_c36a.map List.length).toFinset, Nat.factorial ((lsn_c36a.map List.length).count n) = 9 := by decide +kernel
theorem h4_c36a_c36b : (Wn_c36a.map (Gen.eval aPerm bPerm)).prod = (lsn_c36a.map List.formPerm).prod := by decide +kernel
theorem h5_c36a_c36b : (Wn_c36b.map (Gen.eval aPerm bPerm)).prod = (lsn_c36b.map List.formPerm).prod := by decide +kernel
theorem h6_c36a_c36b : (lsn_c36a.map List.formPerm).prod ∈ alternatingGroup (Fin 9) :=
  Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)
theorem h7_c36a_c36b : m0_c36a_c36b * (lsn_c36a.map List.formPerm).prod * m0_c36a_c36b⁻¹ = (lsn_c36b.map List.formPerm).prod := by decide +kernel
theorem h8_c36a_c36b : (cs_c36a_c36b.all fun c => decide (c * (lsn_c36a.map List.formPerm).prod =
      (lsn_c36a.map List.formPerm).prod * c)) = true := by decide +kernel
theorem h9_c36a_c36b : (cosetList (lsn_c36a.map List.formPerm).prod 9 cs_c36a_c36b).Nodup := by decide +kernel
theorem h10_c36a_c36b : 9 ≤ (cosetList (lsn_c36a.map List.formPerm).prod 9 cs_c36a_c36b).length := by decide +kernel
theorem h11_c36a_c36b : (cs_c36a_c36b.all fun c => !decide (Equiv.Perm.sign (m0_c36a_c36b * c) = 1) ||
      Lws_c36a_c36b.any fun Lw => decide ((Lw.map (Gen.eval aPerm bPerm)).prod = m0_c36a_c36b * c)) = true := by decide +kernel
theorem h12_c36a_c36b : ∀ Lw ∈ Lws_c36a_c36b, ∀ k : Fin 512,
      nfAt k * wordProd Lw * wordProd Wn_c36a ≠ wordProd Wn_c36b * (nfAt k * wordProd Lw) := by
  (intro Lw hLw k; simp only [Lws_c36a_c36b, List.mem_cons, List.mem_nil_iff, or_false] at hLw; rcases hLw with rfl; exacts [hne_of_facts facts_nc_c36a_c36b_0 k])

theorem ncx_c36a_c36b : ¬ IsConj (wordProd Wn_c36a) (wordProd Wn_c36b) :=
  nc_pair_gen Wn_c36a Wn_c36b 18 powz_c36a powz_c36b lsn_c36a lsn_c36b 9
    h1_c36a_c36b h2_c36a_c36b h3_c36a_c36b h4_c36a_c36b h5_c36a_c36b h6_c36a_c36b m0_c36a_c36b h7_c36a_c36b 9 cs_c36a_c36b
    h8_c36a_c36b h9_c36a_c36b h10_c36a_c36b Lws_c36a_c36b h11_c36a_c36b h12_c36a_c36b

end CFSG.LeanEval.Ore.ThM
