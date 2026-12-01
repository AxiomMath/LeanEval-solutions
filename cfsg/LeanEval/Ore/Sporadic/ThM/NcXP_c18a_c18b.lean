module

public import LeanEval.Ore.Sporadic.ThM.NcXW
public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
import all Certificates.Kernel.Th.Max3
import all CFSG.Certificates.Kernel.Th.S.Data.M3_const
import all CFSG.Certificates.Kernel.Th.S.Data.Seed_const
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_Sel
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_const
import Certificates.Kernel.Th.Append

/-!
# Th, Ore: non-conjugacy of the classes `c18a and c18b`

Assembles the chunked kernel facts (`NcXF_c18a_c18b_*`) into `¬ IsConj` of the two class representatives in `J` (ATLAS of Finite Groups).
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.KC.Th.Expr CertificateChecks.KernelTh
  CFSG.KC.Th CFSG.KC.Th.Spec CFSG.LeanEval.Ore.ThD

@[expose] def m0_c18a_c18b : Equiv.Perm (Fin 9) := (([[1, 2, 7], [3, 6, 8, 5]] : List (List (Fin 9))).map List.formPerm).prod
@[expose] def cs_c18a_c18b : List (Equiv.Perm (Fin 9)) := [(([] : List (List (Fin 9))).map List.formPerm).prod]
@[expose] def Lws_c18a_c18b : List (List Gen) := []

abbrev sg_c18a_c18b : Equiv.Perm (Fin 9) := (lsn_c18a.map List.formPerm).prod

theorem h1_c18a_c18b : ∀ l ∈ lsn_c18a, l.Nodup ∧ 2 ≤ l.length := by decide
theorem h2_c18a_c18b : (lsn_c18a.map List.formPerm).Pairwise Equiv.Perm.Disjoint := by decide
theorem h3_c18a_c18b : Nat.factorial (Fintype.card (Fin 9) - (lsn_c18a.map List.length).sum) * (lsn_c18a.map List.length).prod *
      ∏ n ∈ (lsn_c18a.map List.length).toFinset, Nat.factorial ((lsn_c18a.map List.length).count n) = 9 := by decide +kernel
theorem h4_c18a_c18b : (Wn_c18a.map (Gen.eval aPerm bPerm)).prod = (lsn_c18a.map List.formPerm).prod := by decide +kernel
theorem h5_c18a_c18b : (Wn_c18b.map (Gen.eval aPerm bPerm)).prod = (lsn_c18b.map List.formPerm).prod := by decide +kernel
theorem h6_c18a_c18b : (lsn_c18a.map List.formPerm).prod ∈ alternatingGroup (Fin 9) :=
  Equiv.Perm.mem_alternatingGroup.2 (by decide +kernel)
theorem h7_c18a_c18b : m0_c18a_c18b * (lsn_c18a.map List.formPerm).prod * m0_c18a_c18b⁻¹ = (lsn_c18b.map List.formPerm).prod := by decide +kernel
theorem h8_c18a_c18b : (cs_c18a_c18b.all fun c => decide (c * (lsn_c18a.map List.formPerm).prod =
      (lsn_c18a.map List.formPerm).prod * c)) = true := by decide +kernel
theorem h9_c18a_c18b : (cosetList (lsn_c18a.map List.formPerm).prod 9 cs_c18a_c18b).Nodup := by decide +kernel
theorem h10_c18a_c18b : 9 ≤ (cosetList (lsn_c18a.map List.formPerm).prod 9 cs_c18a_c18b).length := by decide +kernel
theorem h11_c18a_c18b : (cs_c18a_c18b.all fun c => !decide (Equiv.Perm.sign (m0_c18a_c18b * c) = 1) ||
      Lws_c18a_c18b.any fun Lw => decide ((Lw.map (Gen.eval aPerm bPerm)).prod = m0_c18a_c18b * c)) = true := by decide +kernel
theorem h12_c18a_c18b : ∀ Lw ∈ Lws_c18a_c18b, ∀ k : Fin 512,
      nfAt k * wordProd Lw * wordProd Wn_c18a ≠ wordProd Wn_c18b * (nfAt k * wordProd Lw) := by
  (intro Lw hLw; simp [Lws_c18a_c18b] at hLw)

theorem ncx_c18a_c18b : ¬ IsConj (wordProd Wn_c18a) (wordProd Wn_c18b) :=
  nc_pair_gen Wn_c18a Wn_c18b 9 powz_c18a powz_c18b lsn_c18a lsn_c18b 9
    h1_c18a_c18b h2_c18a_c18b h3_c18a_c18b h4_c18a_c18b h5_c18a_c18b h6_c18a_c18b m0_c18a_c18b h7_c18a_c18b 9 cs_c18a_c18b
    h8_c18a_c18b h9_c18a_c18b h10_c18a_c18b Lws_c18a_c18b h11_c18a_c18b h12_c18a_c18b

end CFSG.LeanEval.Ore.ThM
