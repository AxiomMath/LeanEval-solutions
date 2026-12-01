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
# Th, Ore: class representatives of order 24 in `M = 2^{1+8}.A9`

Certificate data and kernel-checked specs (`orderOf` and centraliser bound `|C_J| ≤ ...`) for the representatives of the corresponding ATLAS classes of `Th`, computed inside the maximal subgroup `M` of `J`; used by the `ThD` assembly.
-/

public section

namespace CFSG.LeanEval.Ore.ThM

set_option maxRecDepth 100000

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Max3 CFSG.Sporadic.Th.Native CFSG.KC.Th.Expr CertificateChecks.KernelTh
  CFSG.KC.Th CFSG.KC.Th.Spec CFSG.LeanEval.Ore.ThD

/-- ATLAS class 24a -/
@[expose] def W_r24a : List Gen := [Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]
@[expose] def ls_r24a : List (List (Fin 9)) := [[0, 3, 1, 7, 5, 2], [4, 8]]
@[expose] def mask_r24a : ℕ := 3221225475

theorem facts_r24a : TE.Facts (repPairs W_r24a 24 [2, 3] mask_r24a) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem spec_r24a : orderOf (wordProd W_r24a) = 24 ∧
    Nat.card (Subgroup.centralizer ({wordProd W_r24a} : Set J)) ≤ 24 := by
  have h := rep_main W_r24a 24 (by norm_num) [2, 3] mask_r24a facts_r24a (hps_of _ _ (by decide))
    4 (by decide +kernel) ((ls_r24a.map List.formPerm).prod) (by decide +kernel) 6
    (altA2 ls_r24a 12 6 ((([[0, 3, 1, 7, 5, 2]] : List (List (Fin 9))).map List.formPerm).prod) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by norm_num))
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- the representative as an element of `Th` -/
@[expose] noncomputable def r_r24a : CFSG.Blueprint.NativeSporadic.Th := thEquivJ.symm (wordProd W_r24a)

theorem specG_r24a : orderOf r_r24a = 24 ∧ Nat.card (Subgroup.centralizer ({r_r24a} : Set CFSG.Blueprint.NativeSporadic.Th)) ≤ 24 := by
  obtain ⟨h1, h2⟩ := spec_r24a
  refine ⟨?_, ?_⟩
  · rw [← orderOf_thEquivJ, r_r24a, MulEquiv.apply_symm_apply]; exact h1
  · rw [← card_cent_thEquivJ, r_r24a, MulEquiv.apply_symm_apply]; exact h2

theorem comm_r24a : ∃ A B : J, A ∈ M ∧ B ∈ M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W_r24a := by
  refine ⟨wordProd ([Gen.x, Gen.y, Gen.x]), wordProd ([Gen.y, Gen.y, Gen.y, Gen.x, Gen.y]), wordProd_mem_M _, wordProd_mem_M _, ?_⟩
  have := comm_wit [Gen.x, Gen.y, Gen.x] [Gen.y, Gen.y, Gen.y, Gen.x, Gen.y]
  rw [this]
  rfl

/-- ATLAS class 24b -/
@[expose] def W_r24b : List Gen := [Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]
@[expose] def ls_r24b : List (List (Fin 9)) := [[0, 2, 5, 7, 1, 3], [4, 8]]
@[expose] def mask_r24b : ℕ := 3221225475

theorem facts_r24b : TE.Facts (repPairs W_r24b 24 [2, 3] mask_r24b) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem spec_r24b : orderOf (wordProd W_r24b) = 24 ∧
    Nat.card (Subgroup.centralizer ({wordProd W_r24b} : Set J)) ≤ 24 := by
  have h := rep_main W_r24b 24 (by norm_num) [2, 3] mask_r24b facts_r24b (hps_of _ _ (by decide))
    4 (by decide +kernel) ((ls_r24b.map List.formPerm).prod) (by decide +kernel) 6
    (altA2 ls_r24b 12 6 ((([[0, 2, 5, 7, 1, 3]] : List (List (Fin 9))).map List.formPerm).prod) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by norm_num))
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- the representative as an element of `Th` -/
@[expose] noncomputable def r_r24b : CFSG.Blueprint.NativeSporadic.Th := thEquivJ.symm (wordProd W_r24b)

theorem specG_r24b : orderOf r_r24b = 24 ∧ Nat.card (Subgroup.centralizer ({r_r24b} : Set CFSG.Blueprint.NativeSporadic.Th)) ≤ 24 := by
  obtain ⟨h1, h2⟩ := spec_r24b
  refine ⟨?_, ?_⟩
  · rw [← orderOf_thEquivJ, r_r24b, MulEquiv.apply_symm_apply]; exact h1
  · rw [← card_cent_thEquivJ, r_r24b, MulEquiv.apply_symm_apply]; exact h2

theorem comm_r24b : ∃ A B : J, A ∈ M ∧ B ∈ M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W_r24b := by
  refine ⟨wordProd ([Gen.y, Gen.y, Gen.y, Gen.x, Gen.y]), wordProd ([Gen.x, Gen.y, Gen.x]), wordProd_mem_M _, wordProd_mem_M _, ?_⟩
  have := comm_wit [Gen.y, Gen.y, Gen.y, Gen.x, Gen.y] [Gen.x, Gen.y, Gen.x]
  rw [this]
  rfl

/-- ATLAS class 24c -/
@[expose] def W_r24c : List Gen := [Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y]
@[expose] def ls_r24c : List (List (Fin 9)) := [[0, 7, 1, 4], [2, 8], [3, 5, 6]]
@[expose] def mask_r24c : ℕ := 3

theorem facts_r24c : TE.Facts (repPairs W_r24c 24 [2, 3] mask_r24c) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem spec_r24c : orderOf (wordProd W_r24c) = 24 ∧
    Nat.card (Subgroup.centralizer ({wordProd W_r24c} : Set J)) ≤ 24 := by
  have h := rep_main W_r24c 24 (by norm_num) [2, 3] mask_r24c facts_r24c (hps_of _ _ (by decide))
    2 (by decide +kernel) ((ls_r24c.map List.formPerm).prod) (by decide +kernel) 12
    (altA2 ls_r24c 24 12 ((([[0, 7, 1, 4]] : List (List (Fin 9))).map List.formPerm).prod) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by norm_num))
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- the representative as an element of `Th` -/
@[expose] noncomputable def r_r24c : CFSG.Blueprint.NativeSporadic.Th := thEquivJ.symm (wordProd W_r24c)

theorem specG_r24c : orderOf r_r24c = 24 ∧ Nat.card (Subgroup.centralizer ({r_r24c} : Set CFSG.Blueprint.NativeSporadic.Th)) ≤ 24 := by
  obtain ⟨h1, h2⟩ := spec_r24c
  refine ⟨?_, ?_⟩
  · rw [← orderOf_thEquivJ, r_r24c, MulEquiv.apply_symm_apply]; exact h1
  · rw [← card_cent_thEquivJ, r_r24c, MulEquiv.apply_symm_apply]; exact h2

theorem comm_r24c : ∃ A B : J, A ∈ M ∧ B ∈ M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W_r24c := by
  refine ⟨wordProd ([Gen.x, Gen.y]), wordProd ([Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x]), wordProd_mem_M _, wordProd_mem_M _, ?_⟩
  have := comm_wit [Gen.x, Gen.y] [Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x]
  rw [this]
  rfl

/-- ATLAS class 24d -/
@[expose] def W_r24d : List Gen := [Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x, Gen.x, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.y, Gen.x]
@[expose] def ls_r24d : List (List (Fin 9)) := [[0, 4, 1, 7], [2, 8], [3, 6, 5]]
@[expose] def mask_r24d : ℕ := 3

theorem facts_r24d : TE.Facts (repPairs W_r24d 24 [2, 3] mask_r24d) :=
  facts_of (ctx_of max3Data max3_ok max3_hA max3_hB) _ (by kernel_exact (Eq.refl true))

theorem spec_r24d : orderOf (wordProd W_r24d) = 24 ∧
    Nat.card (Subgroup.centralizer ({wordProd W_r24d} : Set J)) ≤ 24 := by
  have h := rep_main W_r24d 24 (by norm_num) [2, 3] mask_r24d facts_r24d (hps_of _ _ (by decide))
    2 (by decide +kernel) ((ls_r24d.map List.formPerm).prod) (by decide +kernel) 12
    (altA2 ls_r24d 24 12 ((([[0, 4, 1, 7]] : List (List (Fin 9))).map List.formPerm).prod) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by norm_num))
  exact ⟨h.1, h.2.trans (by norm_num)⟩

/-- the representative as an element of `Th` -/
@[expose] noncomputable def r_r24d : CFSG.Blueprint.NativeSporadic.Th := thEquivJ.symm (wordProd W_r24d)

theorem specG_r24d : orderOf r_r24d = 24 ∧ Nat.card (Subgroup.centralizer ({r_r24d} : Set CFSG.Blueprint.NativeSporadic.Th)) ≤ 24 := by
  obtain ⟨h1, h2⟩ := spec_r24d
  refine ⟨?_, ?_⟩
  · rw [← orderOf_thEquivJ, r_r24d, MulEquiv.apply_symm_apply]; exact h1
  · rw [← card_cent_thEquivJ, r_r24d, MulEquiv.apply_symm_apply]; exact h2

theorem comm_r24d : ∃ A B : J, A ∈ M ∧ B ∈ M ∧ A * B * A⁻¹ * B⁻¹ = wordProd W_r24d := by
  refine ⟨wordProd ([Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x]), wordProd ([Gen.x, Gen.y]), wordProd_mem_M _, wordProd_mem_M _, ?_⟩
  have := comm_wit [Gen.y, Gen.y, Gen.y, Gen.x, Gen.y, Gen.x] [Gen.x, Gen.y]
  rw [this]
  rfl

end CFSG.LeanEval.Ore.ThM
