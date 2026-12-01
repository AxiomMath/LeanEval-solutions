module

public import LeanEval.Ore.Sporadic.ThM.Rep
public import LeanEval.Ore.Sporadic.ThD.Rank
public import LeanEval.Ore.Sporadic.ThD.Bridge
import all Certificates.Kernel.Th.Max3
import all CFSG.Certificates.Kernel.Th.S.Data.M3_const
import all CFSG.Certificates.Kernel.Th.S.Data.Seed_const
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_Sel
import all CFSG.Certificates.Kernel.Th.S.Data.Sm_const
import Certificates.Kernel.Th.Append

/-!
# Th, Ore: class representatives of order 36 in `M = 2^{1+8}.A9`

Certificate data and kernel-checked specs (`orderOf` and centraliser bound `|C_J| ≤ ...`) for the representatives of the corresponding ATLAS classes of `Th`, computed inside the maximal subgroup `M` of `J`; used by the `ThD` assembly.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.KC.Th.Expr CertificateChecks.KernelTh
  CFSG.KC.Th CFSG.KC.Th.Spec CFSG.LeanEval.Ore.ThD

/-- ATLAS class 18a -/
@[expose] def W_c18a : List Gen := [Gen.x, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]
def ls_c18a : List (List (Fin 9)) := [[0, 3, 4, 5, 2, 1, 7, 8, 6]]
def mask_c18a : ℕ := 280882345924532904592270678787661507531252990738435

theorem facts_c18a : TE.Facts (repPairs W_c18a 18 [2, 3] mask_c18a) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem spec_c18a : orderOf (wordProd W_c18a) = 18 ∧
    Nat.card (Subgroup.centralizer ({wordProd W_c18a} : Set J)) ≤ 72 := by
  have h := rep_main W_c18a 18 (by norm_num) [2, 3] mask_c18a facts_c18a (hps_of _ _ (by decide))
    8 (by decide +kernel) ((ls_c18a.map List.formPerm).prod) (by decide +kernel) 9
    (altA1 ls_c18a 9 (by decide) (by decide) (by decide +kernel))
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- the representative as an element of `Th` -/
@[expose] noncomputable def r_c18a : CFSG.Blueprint.NativeSporadic.Th := thEquivJ.symm (wordProd W_c18a)

theorem specG_c18a : orderOf r_c18a = 18 ∧ Nat.card (Subgroup.centralizer ({r_c18a} : Set CFSG.Blueprint.NativeSporadic.Th)) ≤ 72 := by
  obtain ⟨h1, h2⟩ := spec_c18a
  refine ⟨?_, ?_⟩
  · rw [← orderOf_thEquivJ, r_c18a, MulEquiv.apply_symm_apply]; exact h1
  · rw [← card_cent_thEquivJ, r_c18a, MulEquiv.apply_symm_apply]; exact h2

theorem comm_c18a : ∃ A B : J, A ∈ M ∧ B ∈ M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W_c18a := by
  refine ⟨wordProd ([Gen.x, Gen.x, Gen.x]), wordProd ([Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]), wordProd_mem_M _, wordProd_mem_M _, ?_⟩
  have := comm_wit [Gen.x, Gen.x, Gen.x] [Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]
  rw [this]
  rfl

/-- ATLAS class 18b -/
@[expose] def W_c18b : List Gen := [Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x]
def ls_c18b : List (List (Fin 9)) := [[0, 6, 4, 3, 7, 2, 1, 5, 8]]
def mask_c18b : ℕ := 3

theorem facts_c18b : TE.Facts (repPairs W_c18b 18 [2, 3] mask_c18b) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem spec_c18b : orderOf (wordProd W_c18b) = 18 ∧
    Nat.card (Subgroup.centralizer ({wordProd W_c18b} : Set J)) ≤ 18 := by
  have h := rep_main W_c18b 18 (by norm_num) [2, 3] mask_c18b facts_c18b (hps_of _ _ (by decide))
    2 (by decide +kernel) ((ls_c18b.map List.formPerm).prod) (by decide +kernel) 9
    (altA1 ls_c18b 9 (by decide) (by decide) (by decide +kernel))
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- the representative as an element of `Th` -/
@[expose] noncomputable def r_c18b : CFSG.Blueprint.NativeSporadic.Th := thEquivJ.symm (wordProd W_c18b)

theorem specG_c18b : orderOf r_c18b = 18 ∧ Nat.card (Subgroup.centralizer ({r_c18b} : Set CFSG.Blueprint.NativeSporadic.Th)) ≤ 18 := by
  obtain ⟨h1, h2⟩ := spec_c18b
  refine ⟨?_, ?_⟩
  · rw [← orderOf_thEquivJ, r_c18b, MulEquiv.apply_symm_apply]; exact h1
  · rw [← card_cent_thEquivJ, r_c18b, MulEquiv.apply_symm_apply]; exact h2

theorem comm_c18b : ∃ A B : J, A ∈ M ∧ B ∈ M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W_c18b := by
  refine ⟨wordProd ([Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]), wordProd ([Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x]), wordProd_mem_M _, wordProd_mem_M _, ?_⟩
  have := comm_wit [Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x] [Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x]
  rw [this]
  rfl

/-- ATLAS class 36a -/
@[expose] def W_c36a : List Gen := [Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]
def ls_c36a : List (List (Fin 9)) := [[0, 8, 7, 3, 1, 6, 4, 2, 5]]
def mask_c36a : ℕ := 16725558898897967356151788704486271129485315

theorem facts_c36a : TE.Facts (repPairs W_c36a 36 [2, 3] mask_c36a) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem spec_c36a : orderOf (wordProd W_c36a) = 36 ∧
    Nat.card (Subgroup.centralizer ({wordProd W_c36a} : Set J)) ≤ 36 := by
  have h := rep_main W_c36a 36 (by norm_num) [2, 3] mask_c36a facts_c36a (hps_of _ _ (by decide))
    4 (by decide +kernel) ((ls_c36a.map List.formPerm).prod) (by decide +kernel) 9
    (altA1 ls_c36a 9 (by decide) (by decide) (by decide +kernel))
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- the representative as an element of `Th` -/
@[expose] noncomputable def r_c36a : CFSG.Blueprint.NativeSporadic.Th := thEquivJ.symm (wordProd W_c36a)

theorem specG_c36a : orderOf r_c36a = 36 ∧ Nat.card (Subgroup.centralizer ({r_c36a} : Set CFSG.Blueprint.NativeSporadic.Th)) ≤ 36 := by
  obtain ⟨h1, h2⟩ := spec_c36a
  refine ⟨?_, ?_⟩
  · rw [← orderOf_thEquivJ, r_c36a, MulEquiv.apply_symm_apply]; exact h1
  · rw [← card_cent_thEquivJ, r_c36a, MulEquiv.apply_symm_apply]; exact h2

theorem comm_c36a : ∃ A B : J, A ∈ M ∧ B ∈ M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W_c36a := by
  refine ⟨wordProd ([Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]), wordProd ([Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]), wordProd_mem_M _, wordProd_mem_M _, ?_⟩
  have := comm_wit [Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x] [Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]
  rw [this]
  rfl

/-- ATLAS class 36b -/
@[expose] def W_c36b : List Gen := [Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]
def ls_c36b : List (List (Fin 9)) := [[0, 1, 3, 4, 5, 7, 8, 2, 6]]
def mask_c36b : ℕ := 4489733029880533764721719806104421436383024772022275

theorem facts_c36b : TE.Facts (repPairs W_c36b 36 [2, 3] mask_c36b) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem spec_c36b : orderOf (wordProd W_c36b) = 36 ∧
    Nat.card (Subgroup.centralizer ({wordProd W_c36b} : Set J)) ≤ 36 := by
  have h := rep_main W_c36b 36 (by norm_num) [2, 3] mask_c36b facts_c36b (hps_of _ _ (by decide))
    4 (by decide +kernel) ((ls_c36b.map List.formPerm).prod) (by decide +kernel) 9
    (altA1 ls_c36b 9 (by decide) (by decide) (by decide +kernel))
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- the representative as an element of `Th` -/
@[expose] noncomputable def r_c36b : CFSG.Blueprint.NativeSporadic.Th := thEquivJ.symm (wordProd W_c36b)

theorem specG_c36b : orderOf r_c36b = 36 ∧ Nat.card (Subgroup.centralizer ({r_c36b} : Set CFSG.Blueprint.NativeSporadic.Th)) ≤ 36 := by
  obtain ⟨h1, h2⟩ := spec_c36b
  refine ⟨?_, ?_⟩
  · rw [← orderOf_thEquivJ, r_c36b, MulEquiv.apply_symm_apply]; exact h1
  · rw [← card_cent_thEquivJ, r_c36b, MulEquiv.apply_symm_apply]; exact h2

theorem comm_c36b : ∃ A B : J, A ∈ M ∧ B ∈ M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W_c36b := by
  refine ⟨wordProd ([Gen.y, Gen.x, Gen.y]), wordProd ([Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]), wordProd_mem_M _, wordProd_mem_M _, ?_⟩
  have := comm_wit [Gen.y, Gen.x, Gen.y] [Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]
  rw [this]
  rfl

end CFSG.LeanEval.Ore.ThM
