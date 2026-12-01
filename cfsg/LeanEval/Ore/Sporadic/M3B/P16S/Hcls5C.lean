module

public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5Core
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5CData
public import LeanEval.Ore.Sporadic.M3B.P16S.Hcls5CW

/-!
# M-3B P16: `600 ≤ |C_R(aR)|` from a regular orbit of an explicit subgroup
-/

public section

set_option maxRecDepth 1000000
-- kernel-checked certificate: `decide` over literal word/group data; default heartbeat budget is too small.
set_option maxHeartbeats 4000000

namespace CFSG.LeanEval.Ore.M3B.H5

open Matrix CFSG.LeanEval.Ore.M3B CFSG.LeanEval.Ore.Sporadic

noncomputable def G0 : Γ := evalW g0 WG0
noncomputable def G1 : Γ := evalW g0 WG1
noncomputable def G2 : Γ := evalW g0 WG2

theorem cG0 : (G0 : Mat12) = MG0 := chk_spec chkG0
theorem cG1 : (G1 : Mat12) = MG1 := chk_spec chkG1
theorem cG2 : (G2 : Mat12) = MG2 := chk_spec chkG2

theorem G0_comm : G0 * S1 = S1 * G0 :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, cG0, cS1]; decide +kernel)
theorem G1_comm : G1 * S1 = S1 * G1 :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, cG1, cS1]; decide +kernel)
theorem G2_comm : G2 * S1 = S1 * G2 :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, cG2, cS1]; decide +kernel)

noncomputable def CC : Subgroup Γ := Subgroup.closure {G0, G1, G2}

theorem CC_le : CC ≤ rhoH0.range ⊓ Subgroup.centralizer ({S1} : Set Γ) := by
  refine (Subgroup.closure_le _).2 ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨chk_mem chkG0, Subgroup.mem_centralizer_singleton_iff.2 G0_comm⟩
  · exact ⟨chk_mem chkG1, Subgroup.mem_centralizer_singleton_iff.2 G1_comm⟩
  · exact ⟨chk_mem chkG2, Subgroup.mem_centralizer_singleton_iff.2 G2_comm⟩

noncomputable def cg (i : ℕ) : Γ := if i = 0 then G0 else if i = 1 then G1 else G2
@[expose] def cgM (i : ℕ) : Mat12 := if i = 0 then MG0 else if i = 1 then MG1 else MG2

theorem coe_cg (i : ℕ) : (cg i : Mat12) = cgM i := by
  unfold cg cgM
  split_ifs
  · exact cG0
  · exact cG1
  · exact cG2

theorem cg_mem (i : ℕ) : cg i ∈ CC := by
  unfold cg
  split_ifs
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)
  · exact Subgroup.subset_closure (by simp)

@[expose] def vec0 : Fin 12 → ZMod 3 := fun i => CV0.getD i 0

theorem prod_mulVec (w : List ℕ) (v : Fin 12 → ZMod 3) :
    (((w.map cg).prod : Γ) : Mat12) *ᵥ v = w.foldr (fun i u => cgM i *ᵥ u) v := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, Units.val_mul, ← Matrix.mulVec_mulVec, ih, coe_cg,
      List.foldr_cons]

theorem check_orbit : ∀ k : Fin 600,
    List.ofFn (((CVW.getD k []).foldr (fun i u => cgM i *ᵥ u) vec0)) = CV.getD k [] := by
  decide +kernel

theorem CV_nodup : CV.Nodup := by decide +kernel
theorem CV_len : CV.length = 600 := by decide +kernel

theorem card_CC : 600 ≤ Nat.card CC := by
  have hmem : ∀ k : Fin 600, ((CVW.getD k []).map cg).prod ∈ CC := fun k =>
    Subgroup.list_prod_mem _ (by
      intro y hy
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
      exact cg_mem i)
  have hf : Function.Injective fun k : Fin 600 =>
      (⟨((CVW.getD k []).map cg).prod, hmem k⟩ : CC) := by
    intro k l h
    have h' := congrArg (fun u : CC => ((u : Γ) : Mat12) *ᵥ vec0) h
    simp only [prod_mulVec] at h'
    have h2 := congrArg List.ofFn h'
    rw [check_orbit k, check_orbit l] at h2
    have hk : (k : ℕ) < CV.length := by rw [CV_len]; exact k.2
    have hl : (l : ℕ) < CV.length := by rw [CV_len]; exact l.2
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hl] at h2
    exact Fin.ext ((CV_nodup.getElem_inj_iff).1 h2)
  have := Nat.card_le_card_of_injective _ hf
  rwa [Nat.card_eq_fintype_card (α := Fin 600), Fintype.card_fin] at this

theorem H600_S1 : 600 ≤ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({S1} : Set Γ)) :=
  le_trans card_CC (Subgroup.card_le_of_le CC_le)

end CFSG.LeanEval.Ore.M3B.H5

end
