module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Core

/-!
# M-3B P16: an explicit subgroup of order 16 of `C_R(S2)`
-/

public section

set_option maxRecDepth 1000000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 4000000

namespace CFSG.LeanEval.Ore.M3B.H5

open CFSG.LeanEval.Ore.M3B

noncomputable def TT : Subgroup Γ := Subgroup.closure {T0, T1, T2}

theorem TT_le : TT ≤ rhoH0.range ⊓ Subgroup.centralizer ({S2} : Set Γ) := by
  refine (Subgroup.closure_le _).2 ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨T0_mem, Subgroup.mem_centralizer_singleton_iff.2 T0_comm⟩
  · exact ⟨T1_mem, Subgroup.mem_centralizer_singleton_iff.2 T1_comm⟩
  · exact ⟨T2_mem, Subgroup.mem_centralizer_singleton_iff.2 T2_comm⟩

/-- right multiplication keeps the 16-element list `TL` -/
def Pq (y : Γ) : Prop := ∀ M ∈ TL, M * (y : Mat12) ∈ TL

theorem Pq_one : Pq 1 := by
  intro M hM
  simpa using hM

theorem Pq_mul {a b : Γ} (ha : Pq a) (hb : Pq b) : Pq (a * b) := by
  intro M hM
  rw [Units.val_mul, ← Matrix.mul_assoc]
  exact hb _ (ha M hM)

theorem Pq_pow {a : Γ} (ha : Pq a) (n : ℕ) : Pq (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Pq_one
  | succ n ih => rw [pow_succ]; exact Pq_mul ih ha

theorem Pq_inv {a : Γ} (ha : Pq a) : Pq a⁻¹ := by
  have h : a⁻¹ = a ^ (orderOf a - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ']
    have := orderOf_pos a
    rw [Nat.sub_add_cancel this]
    exact pow_orderOf_eq_one a
  rw [h]
  exact Pq_pow ha _

theorem TL_len : TL.length = 16 := by decide +kernel

theorem TL_getD_mem {n : ℕ} (hn : n < 16) : TL.getD n 1 ∈ TL := by
  have : n < TL.length := by rw [TL_len]; exact hn
  rw [List.getD_eq_getElem _ _ this]
  exact List.getElem_mem this

theorem TL_close {g : Mat12} {σ : List ℕ}
    (h : ∀ k : Fin 16, σ.getD k 0 < 16 ∧ TL.getD k 1 * g = TL.getD (σ.getD k 0) 1) :
    ∀ M ∈ TL, M * g ∈ TL := by
  intro M hM
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hM
  have hk16 : k < 16 := by rw [TL_len] at hk; exact hk
  obtain ⟨h1, h2⟩ := h ⟨k, hk16⟩
  rw [List.getD_eq_getElem _ _ hk] at h2
  rw [h2]
  exact TL_getD_mem h1

theorem TL_sig0 : ∀ k : Fin 16, ([1, 0, 4, 7, 2, 10, 12, 3, 11, 14, 5, 8, 6, 15, 9, 13] : List ℕ).getD k 0 < 16 ∧
    TL.getD k 1 * MT0 = TL.getD (([1, 0, 4, 7, 2, 10, 12, 3, 11, 14, 5, 8, 6, 15, 9, 13] : List ℕ).getD k 0) 1 := by decide +kernel

theorem TL_T0 : ∀ M ∈ TL, M * MT0 ∈ TL := TL_close TL_sig0

theorem TL_sig1 : ∀ k : Fin 16, ([2, 4, 0, 6, 1, 9, 3, 12, 13, 5, 14, 15, 7, 8, 10, 11] : List ℕ).getD k 0 < 16 ∧
    TL.getD k 1 * MT1 = TL.getD (([2, 4, 0, 6, 1, 9, 3, 12, 13, 5, 14, 15, 7, 8, 10, 11] : List ℕ).getD k 0) 1 := by decide +kernel

theorem TL_T1 : ∀ M ∈ TL, M * MT1 ∈ TL := TL_close TL_sig1

theorem TL_sig2 : ∀ k : Fin 16, ([3, 5, 6, 8, 9, 11, 13, 1, 10, 15, 0, 7, 4, 14, 2, 12] : List ℕ).getD k 0 < 16 ∧
    TL.getD k 1 * MT2 = TL.getD (([3, 5, 6, 8, 9, 11, 13, 1, 10, 15, 0, 7, 4, 14, 2, 12] : List ℕ).getD k 0) 1 := by decide +kernel

theorem TL_T2 : ∀ M ∈ TL, M * MT2 ∈ TL := TL_close TL_sig2

theorem TL_one : (1 : Mat12) ∈ TL := by decide +kernel
theorem TL_nodup : TL.Nodup := by decide +kernel

theorem Pq_T0 : Pq T0 := by intro M hM; rw [cT0]; exact TL_T0 M hM
theorem Pq_T1 : Pq T1 := by intro M hM; rw [cT1]; exact TL_T1 M hM
theorem Pq_T2 : Pq T2 := by intro M hM; rw [cT2]; exact TL_T2 M hM

theorem mem_TL_of_mem_TT {x : Γ} (hx : x ∈ TT) : (x : Mat12) ∈ TL := by
  have : Pq x := by
    refine Subgroup.closure_induction (p := fun x _ => Pq x) ?_ ?_ ?_ ?_ hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact Pq_T0
      · exact Pq_T1
      · exact Pq_T2
    · exact Pq_one
    · intro a b _ _ ha hb
      exact Pq_mul ha hb
    · intro a _ ha
      exact Pq_inv ha
  simpa using this 1 TL_one

noncomputable def tg (i : ℕ) : Γ := if i = 0 then T0 else if i = 1 then T1 else T2
@[expose] def tgM (i : ℕ) : Mat12 := if i = 0 then MT0 else if i = 1 then MT1 else MT2

theorem coe_tg (i : ℕ) : (tg i : Mat12) = tgM i := by
  unfold tg tgM
  split_ifs
  · exact cT0
  · exact cT1
  · exact cT2

theorem tg_mem (i : ℕ) : tg i ∈ TT := by
  unfold tg
  split_ifs
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)

theorem coe_prod (w : List ℕ) : (((w.map tg).prod : Γ) : Mat12) = (w.map tgM).prod := by
  induction w with
  | nil => simp
  | cons i w ih => rw [List.map_cons, List.prod_cons, Units.val_mul, ih, coe_tg, List.map_cons,
      List.prod_cons]

theorem TW_check : ∀ k : Fin 16, ((TW.getD k []).map tgM).prod = TL.getD k 1 := by
  decide +kernel

theorem card_TT : Nat.card TT = 16 := by
  apply le_antisymm
  · have hf : Function.Injective fun x : TT =>
        (⟨TL.idxOf ((x : Γ) : Mat12), by
          have := List.idxOf_lt_length_iff.2 (mem_TL_of_mem_TT x.2)
          rw [TL_len] at this
          exact this⟩ : Fin 16) := by
      intro x y h
      have h' := congrArg Fin.val h
      simp only at h'
      have hx := mem_TL_of_mem_TT x.2
      have : ((x : Γ) : Mat12) = ((y : Γ) : Mat12) :=
        (List.idxOf_inj (x := ((x : Γ) : Mat12)) (y := ((y : Γ) : Mat12)) (l := TL) hx).1 h'
      exact Subtype.ext (Units.ext this)
    have := Nat.card_le_card_of_injective _ hf
    rwa [Nat.card_eq_fintype_card (α := Fin 16), Fintype.card_fin] at this
  · have hmem : ∀ k : Fin 16, ((TW.getD k []).map tg).prod ∈ TT := fun k =>
      Subgroup.list_prod_mem _ (by
        intro y hy
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
        exact tg_mem i)
    have hf : Function.Injective fun k : Fin 16 =>
        (⟨((TW.getD k []).map tg).prod, hmem k⟩ : TT) := by
      intro k l h
      have h' := congrArg (fun u : TT => ((u : Γ) : Mat12)) h
      simp only [coe_prod, TW_check] at h'
      have hk : (k : ℕ) < TL.length := by rw [TL_len]; exact k.2
      have hl : (l : ℕ) < TL.length := by rw [TL_len]; exact l.2
      rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl] at h'
      exact Fin.ext ((TL_nodup.getElem_inj_iff).1 h')
    have := Nat.card_le_card_of_injective _ hf
    rwa [Nat.card_eq_fintype_card (α := Fin 16), Fintype.card_fin] at this

theorem sixteen_dvd :
    16 ∣ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({S2} : Set Γ)) := by
  rw [← card_TT]
  exact Subgroup.card_dvd_of_le TT_le

end CFSG.LeanEval.Ore.M3B.H5

end
