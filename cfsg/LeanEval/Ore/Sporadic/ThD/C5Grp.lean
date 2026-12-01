module

public import LeanEval.Ore.Sporadic.ThD.C5Facts
public import LeanEval.Ore.Sporadic.Rank.NotInv
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive

/-!
# `L = C(c5)`, `u0 = el5 1`: `|C_L(u0)| = 30` and `u0 ≁_L u0⁻¹`

From the kernel facts of `C5Facts.lean` and the corpus `thFive_complete`.
-/

public section

namespace CertificateChecks.KernelThList

open CFSG.Sporadic.Th CFSG.KC.Th CFSG.KC.Th.BigS CFSG.KC.Th.Spec CFSG.KC.Th.Spec.FwdRel
  CFSG.KC.ThCent CFSG.KD.ThCent.L CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThSlp
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThList
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFiveNative CFSG.KD CFSG.KD.ThCent
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThFive

local notation "𝕄" g:max =>
  ((Subtype.val g : GL (Fin 248) (ZMod 2)) : Matrix (Fin 248) (Fin 248) (ZMod 2))

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 1000000

@[expose] noncomputable abbrev Lc : Subgroup J := Subgroup.centralizer ({c5} : Set J)

theorem el5_mem (i : ℕ) (hi : i < 3000) : el5 i ∈ Lc := thFive_mem i hi

theorem card_Lc : Nat.card Lc = 3000 := thFive_complete.2

theorem Ew_mat (i : ℕ) (hi : i < 3000) : 𝕄 (el5 i) = pkMat (Ew i) := by
  have hiE : i < L5.E.length := by rw [E5_length]; exact hi
  rw [el5_mat i hiE]
  unfold Ew
  rw [List.getD_eq_getElem _ _ hiE]

theorem Einv_mat (i : ℕ) (hi : i < 3000) (h : mB (Ew i) (Einv i) = ThS.ONE) :
    𝕄 ((el5 i)⁻¹) = pkMat (Einv i) := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  unfold mB at h
  have h1 : 𝕄 (el5 i) * pkMat (Einv i) = 1 := by
    rw [Ew_mat i hi, ← pkMat_mulB hk, h, pkMat_one hk]
  have h2 := mat_inv_mul (el5 i)
  calc 𝕄 ((el5 i)⁻¹) = 𝕄 ((el5 i)⁻¹) * (𝕄 (el5 i) * pkMat (Einv i)) := by rw [h1, Matrix.mul_one]
    _ = (𝕄 ((el5 i)⁻¹) * 𝕄 (el5 i)) * pkMat (Einv i) := by rw [Matrix.mul_assoc]
    _ = pkMat (Einv i) := by rw [h2, Matrix.one_mul]

@[expose] noncomputable def u0 : J := el5 1

theorem u0_mem : u0 ∈ Lc := el5_mem 1 (by norm_num)

theorem u0_cube : u0 ^ 3 = 1 := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  apply mat_inj
  have hU : 𝕄 u0 = pkMat (Ew 1) := Ew_mat 1 (by norm_num)
  have h := k_order3.1
  unfold mB at h
  rw [mat_pow, pow_succ, pow_succ, pow_one, hU, ← pkMat_mulB hk, ← pkMat_mulB hk, h,
    pkMat_one hk, mat_one]

/-- the conjugates `g u0 g⁻¹` of the repIdx elements -/
@[expose] noncomputable def cj (i : ℕ) : J := el5 i * u0 * (el5 i)⁻¹

theorem cj_mat (i : ℕ) (hi : i ∈ repIdx) :
    𝕄 (cj i) = pkMat (mB (mB (Ew i) (Ew 1)) (Einv i)) := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  have hi3 : i < 3000 := k_conj.2.1 i hi
  have hinv := k_conj.2.2.1 i hi
  have hU : 𝕄 u0 = pkMat (Ew 1) := Ew_mat 1 (by norm_num)
  have hE := Ew_mat i hi3
  have hEi := Einv_mat i hi3 hinv
  have key : 𝕄 (cj i) = 𝕄 (el5 i) * 𝕄 u0 * 𝕄 ((el5 i)⁻¹) := by
    unfold cj; rw [mat_mul, mat_mul]
  rw [key, hE, hU, hEi]
  unfold mB
  rw [pkMat_mulB hk, pkMat_mulB hk]

theorem cj_inj : ∀ i ∈ repIdx, ∀ j ∈ repIdx, cj i = cj j → i = j := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  intro i hi j hj e
  have e1 := congrArg (fun g : J => 𝕄 g) e
  simp only [cj_mat i hi, cj_mat j hj] at e1
  have e2 := pkMat_inj (inLayout_mulB hk _ _) (inLayout_mulB hk _ _) e1
  exact List.inj_on_of_nodup_map k_conj.2.2.2 hi hj e2

theorem finite_J' : Finite J :=
  Nat.finite_of_card_ne_zero (by rw [CFSG.Sporadic.Th.Max3.natCard_J]; norm_num)

theorem u0_ne_one : u0 ≠ 1 := by
  intro h
  have h0 : cj 0 = 1 := by unfold cj; rw [h]; simp
  have h3 : cj 3 = 1 := by unfold cj; rw [h]; simp
  have := cj_inj 0 (by decide) 3 (by decide) (h0.trans h3.symm)
  omega

/-- `g_i` as an element of `Lc` (junk for `i ≥ 3000`) -/
@[expose] noncomputable def gL (i : ℕ) : ↥Lc := if h : i < 3000 then ⟨el5 i, el5_mem i h⟩ else 1

@[expose] noncomputable def uL : ↥Lc := ⟨u0, u0_mem⟩

theorem coe_gL (i : ℕ) (h : i < 3000) : ((gL i : ↥Lc) : J) = el5 i := by
  unfold gL; rw [dif_pos h]

theorem coe_uL : ((uL : ↥Lc) : J) = u0 := rfl

theorem orderOf_uL : orderOf uL = 3 := by
  have h3 : uL ^ 3 = 1 := Subtype.ext (by simpa [uL] using u0_cube)
  have h1 : uL ≠ 1 := fun h => u0_ne_one (by simpa [uL] using congrArg Subtype.val h)
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  exact orderOf_eq_prime h3 h1

theorem ncard_conj : 100 ≤ (conjugatesOf uL).ncard := by
  classical
  haveI := finite_J'
  let f : ℕ → ↥Lc := fun i => gL i * uL * (gL i)⁻¹
  have hf : ∀ i ∈ repIdx, ((f i : ↥Lc) : J) = cj i := by
    intro i hi
    have h3 := k_conj.2.1 i hi
    simp only [f, cj, Subgroup.coe_mul, Subgroup.coe_inv, coe_gL i h3]
    rfl
  have hsub : ((repIdx.toFinset.image f : Finset ↥Lc) : Set ↥Lc) ⊆ conjugatesOf uL := by
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact isConj_iff.2 ⟨gL i, rfl⟩
  have hinj : Set.InjOn f (repIdx.toFinset : Set ℕ) := by
    intro i hi j hj e
    simp only [Finset.mem_coe, List.mem_toFinset] at hi hj
    exact cj_inj i hi j hj ((hf i hi).symm.trans ((congrArg Subtype.val e).trans (hf j hj)))
  have hcard : (repIdx.toFinset.image f).card = 100 := by
    rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup k_conj.1]
    decide +kernel
  calc 100 = ((repIdx.toFinset.image f : Finset ↥Lc) : Set ↥Lc).ncard := by
        rw [Set.ncard_coe_finset, hcard]
    _ ≤ (conjugatesOf uL).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

theorem card_cent_le : Nat.card (Subgroup.centralizer ({uL} : Set ↥Lc)) ≤ 30 := by
  haveI := finite_J'
  have h1 := Subgroup.index_centralizer_eq_ncard uL
  have h2 := Subgroup.card_mul_index (Subgroup.centralizer ({uL} : Set ↥Lc))
  rw [h1] at h2
  have hc : Nat.card ↥Lc = 3000 := card_Lc
  rw [hc] at h2
  have h3 := ncard_conj
  by_contra hlt
  have hlt : 31 ≤ Nat.card (Subgroup.centralizer ({uL} : Set ↥Lc)) := by omega
  have : 31 * 100 ≤ Nat.card (Subgroup.centralizer ({uL} : Set ↥Lc)) *
      (conjugatesOf uL).ncard := Nat.mul_le_mul hlt h3
  omega

theorem el5_comm_u0 (i : ℕ) (hi : i ∈ centIdx) : el5 i * u0 = u0 * el5 i := by
  obtain ⟨-, -, -, hk⟩ := KernelThCent.fwd_mats
  have hi3 : i < 3000 := k_cent.2.1 i hi
  have h := k_cent.2.2 i hi
  unfold mB at h
  apply mat_inj
  have hU : 𝕄 u0 = pkMat (Ew 1) := Ew_mat 1 (by norm_num)
  rw [mat_mul, mat_mul, Ew_mat i hi3, hU, ← pkMat_mulB hk, ← pkMat_mulB hk, h]

theorem card_cent_ge : 30 ≤ Nat.card (Subgroup.centralizer ({uL} : Set ↥Lc)) := by
  classical
  haveI := finite_J'
  haveI : Fintype (Subgroup.centralizer ({uL} : Set ↥Lc)) := Fintype.ofFinite _
  let F : ℕ → Subgroup.centralizer ({uL} : Set ↥Lc) := fun i =>
    if h : i ∈ centIdx then ⟨gL i, by
      rw [Subgroup.mem_centralizer_singleton_iff]
      apply Subtype.ext
      have h3 := k_cent.2.1 i h
      simp only [Subgroup.coe_mul, coe_gL i h3]
      simpa [uL] using el5_comm_u0 i h⟩ else 1
  have hinj : Set.InjOn F (centIdx.toFinset : Set ℕ) := by
    intro i hi j hj e
    simp only [Finset.mem_coe, List.mem_toFinset] at hi hj
    have hi3 := k_cent.2.1 i hi
    have hj3 := k_cent.2.1 j hj
    simp only [F, dif_pos hi, dif_pos hj, Subtype.mk.injEq] at e
    have e2 : el5 i = el5 j := by
      have := congrArg Subtype.val e
      rwa [coe_gL i hi3, coe_gL j hj3] at this
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact thFive_facts.list_ne j hj3 i h e2.symm
    · exact thFive_facts.list_ne i hi3 j h e2
  have := Finset.card_le_card_of_injOn F (s := centIdx.toFinset) (t := Finset.univ)
    (fun i _ => Finset.mem_univ _) hinj
  rw [List.toFinset_card_of_nodup k_cent.1, Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  have hl : centIdx.length = 30 := by decide +kernel
  omega

theorem card_cent : Nat.card (Subgroup.centralizer ({uL} : Set ↥Lc)) = 30 :=
  le_antisymm card_cent_le card_cent_ge

theorem uL_not_conj_inv : ¬ IsConj uL uL⁻¹ := by
  haveI := finite_J'
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine CFSG.LeanEval.Ore.Rank.not_isConj_inv_of_arith (p := 3) (c := 30) (by norm_num)
    (by norm_num) orderOf_uL ?_ card_cent ?_
  · rw [card_Lc]; norm_num
  · intro e he h1 h2
    rw [card_Lc] at h1 h2
    simp only [Nat.mem_divisors] at he
    obtain ⟨he, -⟩ := he
    have : e ∈ Nat.divisors 2 := Nat.mem_divisors.2 ⟨by simpa using he, by norm_num⟩
    have hd : Nat.divisors 2 = {1, 2} := by decide
    rw [hd] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl
    · rfl
    · exact absurd h2 (by norm_num)


end CertificateChecks.KernelThList

end
