module

public import LeanEval.Ore.Sporadic.ThM.Rep
public import LeanEval.Ore.Sporadic.ThM.CentHalf
public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
import all Certificates.Kernel.Th.Max3
import all CFSG.Certificates.Kernel.Th.S.Data.M3_const
import all CFSG.Certificates.Kernel.Th.S.Data.Seed_const
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_Sel
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_const
import Certificates.Kernel.Th.Append

/-!
# Th, Ore: class representatives of order 8 (b) in `M = 2^{1+8}.A9`

Certificate data and kernel-checked specs (`orderOf` and centraliser bound `|C_J| ≤ ...`) for the representatives of the corresponding ATLAS classes of `Th`, computed inside the maximal subgroup `M` of `J`; used by the `ThD` assembly.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.KC.Th.Expr CertificateChecks.KernelTh
  CFSG.KC.Th CFSG.KC.Th.Spec CFSG.LeanEval.Ore.ThD

/-- ATLAS class 8b -/
@[expose] def W_c8b : List Gen := [Gen.x, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]
def ls_c8b : List (List (Fin 9)) := [[0, 7, 1, 3], [5, 8]]
def mask_c8b : ℕ := 149843930415167627106316667030079370552094534812770917561258310989606295914461962037024933252060910705630820733288676646603725387682430574043070467

theorem facts_c8b : TE.Facts (repPairs W_c8b 8 [2] mask_c8b) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

def Mw_c8b : List Gen := [Gen.y, Gen.x, Gen.x, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]

theorem factsL_c8b : TE.Facts (repLift Mw_c8b W_c8b) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem spec_c8b : orderOf (wordProd W_c8b) = 8 ∧
    Nat.card (Subgroup.centralizer ({wordProd W_c8b} : Set J)) ≤ 96 := by
  have h := rep_main_half W_c8b 8 (by norm_num) [2] mask_c8b facts_c8b (hps_of _ _ (by decide))
    8 (by decide +kernel) ((ls_c8b.map List.formPerm).prod) (by decide +kernel) 12
    ((fun hσ => (altA2 ls_c8b 48 24 ((([[0, 7, 1, 3]] : List (List (Fin 9))).map List.formPerm).prod) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by norm_num) hσ).trans (by norm_num)))
    Mw_c8b factsL_c8b (by decide +kernel)
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- the representative as an element of `Th` -/
@[expose] noncomputable def r_c8b : CFSG.Blueprint.NativeSporadic.Th := thEquivJ.symm (wordProd W_c8b)

theorem specG_c8b : orderOf r_c8b = 8 ∧ Nat.card (Subgroup.centralizer ({r_c8b} : Set CFSG.Blueprint.NativeSporadic.Th)) ≤ 96 := by
  obtain ⟨h1, h2⟩ := spec_c8b
  refine ⟨?_, ?_⟩
  · rw [← orderOf_thEquivJ, r_c8b, MulEquiv.apply_symm_apply]; exact h1
  · rw [← card_cent_thEquivJ, r_c8b, MulEquiv.apply_symm_apply]; exact h2

theorem comm_c8b : ∃ A B : J, A ∈ M ∧ B ∈ M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W_c8b := by
  refine ⟨wordProd ([Gen.x, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]), wordProd ([Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y]), wordProd_mem_M _, wordProd_mem_M _, ?_⟩
  have := comm_wit [Gen.x, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y] [Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y]
  rw [this]
  rfl

/-- `RepSpec 13` (Th class 8b, no rank invariant exported) for `r_c8b` -/
theorem repSpec_c8b : CFSG.LeanEval.Ore.ThD.RepSpec 13 r_c8b :=
  CFSG.LeanEval.Ore.ThD.RepSpec.of_none (by decide) (by
    obtain ⟨h1, h2⟩ := specG_c8b
    exact ⟨by rw [h1]; decide, h2.trans (by decide)⟩)

end CFSG.LeanEval.Ore.ThM
