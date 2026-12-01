module

public import LeanEval.Ore.Sporadic.J4Two.PM2
public import LeanEval.Ore.Sporadic.J4D.Gen
public import LeanEval.Ore.Sporadic.Local.CoverPrio

/-!
# J4-2: `|P_M| = 1024` and conjugation of 2-elements of `M24` into `P_M`
-/

public section

namespace CFSG.LeanEval.Ore.J4Two

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CertificateChecks.KernelJ4Count.Stars

theorem code_strict : ∀ l, l < 1024 → ∀ k < l, codeL (Ldat.getD k []) < codeL (Ldat.getD l []) := by
  have h := chkSorted_true
  intro l
  induction l with
  | zero => intro _ k hk; omega
  | succ l ih =>
    intro hl k hk
    have h1 := all_of h (show l < 1023 by omega)
    simp only [decide_eq_true_eq] at h1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact (ih (by omega) k hk).trans h1
    · exact h1

theorem Ldat_inj {k l : Nat} (hk : k < 1024) (hl : l < 1024) (h : Ldat.getD k [] = Ldat.getD l []) :
    k = l := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · have := code_strict l hl k h1; rw [h] at this; omega
  · have := code_strict k hk l h1; rw [h] at this; omega

theorem card_PM : Nat.card PM = 1024 := by
  classical
  haveI : Finite PM := inferInstance
  apply le_antisymm
  · let f : PM → Fin 1024 := fun x => ⟨(PM_tl_mem x x.2).choose, (PM_tl_mem x x.2).choose_spec.1⟩
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      apply tl_injective
      have hx := (PM_tl_mem x x.2).choose_spec.2
      have hy := (PM_tl_mem y y.2).choose_spec.2
      have : (PM_tl_mem x x.2).choose = (PM_tl_mem y y.2).choose := congrArg Fin.val hxy
      rw [hx, hy, this]
    simpa using Nat.card_le_card_of_injective f hf
  · have hW : ∀ k < 1024, ∀ j ∈ Wdat.getD k [], j < 4 := by
      have := chkId_true; unfold chkId at this
      have h2 := (Bool.and_eq_true_iff.1 this).2
      intro k hk j hj
      have hmem : Wdat.getD k [] ∈ Wdat := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [Wdat_length]; exact hk)]
        exact List.getElem_mem _
      have := (List.all_eq_true.1 h2) _ hmem
      simpa using (List.all_eq_true.1 this) j hj
    let g : Fin 1024 → PM := fun k => ⟨((Wdat.getD k []).map gP).prod, prod_mem_PM (hW k k.2)⟩
    have hg : Function.Injective g := by
      intro k l hkl
      have h1 := congrArg (fun x : PM => tl (x : Equiv.Perm (Fin 24))) hkl
      simp only [g, tl_prodG] at h1
      have hL := chkL_true
      have hk := all_of hL k.2
      have hl := all_of hL l.2
      simp only [beq_iff_eq] at hk hl
      exact Fin.ext (Ldat_inj k.2 l.2 (by rw [hk, hl]; exact h1))
    simpa using Nat.card_le_card_of_injective g hg

end CFSG.LeanEval.Ore.J4Two
