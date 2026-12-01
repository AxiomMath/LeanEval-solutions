module

public import LeanEval.Ore.Sporadic.Fi23.KX.R12All

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem r12_vcs : Fi23Tab.fast.path.Valid r12cs := chkValid_sound r12_valid.1
theorem r12_vP : Fi23Tab.fast.path.Valid r12P := chkValid_sound r12_valid.2

theorem valid_app12 {x y : List PA} (hx : Fi23Tab.fast.path.Valid x) (hy : Fi23Tab.fast.path.Valid y) :
    Fi23Tab.fast.path.Valid (x ++ y) := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact hx a h
  · exact hy a h

theorem r12_ev : ∀ j < 6, Fi23Tab.fast.path.ev r12cs j =
    Fi23Tab.fast.path.ev (invPath r12P ++ cs ⟨12, by decide⟩ ++ r12P) j := by
  intro j hj
  have h := r12_conj
  unfold r12ConjB at h
  simpa using List.all_eq_true.1 h j (List.mem_range.2 hj)

theorem r12_perm : Fi23Tab.fast.path.perm r12cs =
    (Fi23Tab.fast.path.perm r12P)⁻¹ * Fi23Tab.fast.path.perm (cs ⟨12, by decide⟩) *
      Fi23Tab.fast.path.perm r12P := by
  have hv : Fi23Tab.fast.path.Valid (invPath r12P ++ cs ⟨12, by decide⟩ ++ r12P) :=
    valid_app12 (valid_app12 (Fi23Tab.fast.path.valid_inv r12_vP) (hvc _)) r12_vP
  have h1 := Fi23Tab.fast.perm_eq_of_base r12_vcs hv r12_ev
  rw [h1]
  have h2 := Fi23Tab.fast.path.perm_inv r12P
  unfold PathData.perm at h2 ⊢
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, h2]

theorem r12_cent : Nat.card (Subgroup.centralizer
    ({(⟨Fi23Tab.fast.path.perm r12cs, Fi23Tab.fast.path.perm_mem _ r12_vcs⟩ : Gp)} : Set Gp))
      ≤ Nprod r12A 0 6 :=
  cent_card_le (Fi23Tab.fast.path.perm_mem _ r12_vcs)
    (Fi23Tab.fast.setupF 3 15 r12FX (fun _ => none) r12_vcs r12_vcs
      (fun i _ e j h => by simp at h) (fxAll_sound r12_vcs r12_fx)) r12A r12_hcls

/-- **Class 12: the direct centraliser bound for the frozen representative.** -/
theorem cent12_le : Nat.card (Subgroup.centralizer
    ({(⟨Fi23Tab.fast.path.perm (cs ⟨12, by decide⟩), Fi23Tab.fast.path.perm_mem _ (hvc _)⟩ : Gp)} : Set Gp))
      ≤ Nprod (A ⟨12, by decide⟩) 0 6 := by
  set h : Gp := ⟨Fi23Tab.fast.path.perm r12P, Fi23Tab.fast.path.perm_mem _ r12_vP⟩ with hh
  set g0 : Gp := ⟨Fi23Tab.fast.path.perm (cs ⟨12, by decide⟩), Fi23Tab.fast.path.perm_mem _ (hvc _)⟩
    with hg0
  have hconj : (MulAut.conj h⁻¹) g0 =
      ⟨Fi23Tab.fast.path.perm r12cs, Fi23Tab.fast.path.perm_mem _ r12_vcs⟩ := by
    apply Subtype.ext
    simp only [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    rw [r12_perm]
  have := card_centralizer_equiv (MulAut.conj h⁻¹) g0
  rw [hconj] at this
  rw [← this]
  exact r12_cent.trans r12_nprod.le


end CFSG.LeanEval.Ore.Fi23S.Asm
