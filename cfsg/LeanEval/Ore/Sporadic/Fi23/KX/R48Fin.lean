module

public import LeanEval.Ore.Sporadic.Fi23.KX.R48All

/-!
# Fi23 class `r48`: the centraliser bound through a conjugate with four base points in `Fix`

`tauK 48` is frozen (`Fi24′` fusion is built on it), but its own search is expensive (the 25344-wide level 2
is free).  `r48cs` is the conjugate `P⁻¹ · tauK 48 · P` whose first four base points are fixed points; the
search of the conjugate (`R48All.r48_hcls`) is cheap, and the bound transfers by conjugacy.
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S.Asm

open Equiv CFSG.LeanEval.Ore.CertKitBig Fi23Tables Wit

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem r48_vcs : Fi23Tab.fast.path.Valid r48cs := chkValid_sound r48_valid.1
theorem r48_vP : Fi23Tab.fast.path.Valid r48P := chkValid_sound r48_valid.2

private theorem valid_app {x y : List PA} (hx : Fi23Tab.fast.path.Valid x) (hy : Fi23Tab.fast.path.Valid y) :
    Fi23Tab.fast.path.Valid (x ++ y) := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact hx a h
  · exact hy a h

theorem r48_ev : ∀ j < 6, Fi23Tab.fast.path.ev r48cs j =
    Fi23Tab.fast.path.ev (invPath r48P ++ cs ⟨48, by decide⟩ ++ r48P) j := by
  intro j hj
  have h := r48_conj
  unfold r48ConjB at h
  simpa using List.all_eq_true.1 h j (List.mem_range.2 hj)

theorem r48_perm : Fi23Tab.fast.path.perm r48cs =
    (Fi23Tab.fast.path.perm r48P)⁻¹ * Fi23Tab.fast.path.perm (cs ⟨48, by decide⟩) *
      Fi23Tab.fast.path.perm r48P := by
  have hv : Fi23Tab.fast.path.Valid (invPath r48P ++ cs ⟨48, by decide⟩ ++ r48P) :=
    valid_app (valid_app (Fi23Tab.fast.path.valid_inv r48_vP) (hvc _)) r48_vP
  have h1 := Fi23Tab.fast.perm_eq_of_base r48_vcs hv r48_ev
  rw [h1]
  have h2 := Fi23Tab.fast.path.perm_inv r48P
  unfold PathData.perm at h2 ⊢
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, h2]

theorem r48_hFX : ∀ fp ∈ ([] : List (List ℕ × List ℕ)), ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧
    (∀ y ∈ fp.1, y < 31671) ∧ (∀ y ∈ fp.2, y < 31671) ∧
    (∀ y < 31671, (y ∈ fp.1 ↔ app (Fi23Tab.fast.path.perm r48cs ^ e) y = y)) ∧
    (∀ y < 31671, (y ∈ fp.2 ↔ app (Fi23Tab.fast.path.perm r48cs ^ e) y = y)) :=
  fun fp hfp => absurd hfp List.not_mem_nil

/-- the centraliser of the conjugate is bounded by the search -/
theorem r48_cent : Nat.card (Subgroup.centralizer
    ({(⟨Fi23Tab.fast.path.perm r48cs, Fi23Tab.fast.path.perm_mem _ r48_vcs⟩ : Gp)} : Set Gp))
      ≤ Nprod r48A 0 6 :=
  cent_card_le (Fi23Tab.fast.path.perm_mem _ r48_vcs)
    (Fi23Tab.fast.setupF 3 0 [] (fun _ => none) r48_vcs r48_vcs
      (fun i _ e j h => by simp at h) r48_hFX) r48A r48_hcls

/-- **Class 48: the direct centraliser bound for the frozen representative.** -/
theorem cent48_le : Nat.card (Subgroup.centralizer
    ({(⟨Fi23Tab.fast.path.perm (cs ⟨48, by decide⟩), Fi23Tab.fast.path.perm_mem _ (hvc _)⟩ : Gp)} : Set Gp))
      ≤ Nprod (A ⟨48, by decide⟩) 0 6 := by
  set h : Gp := ⟨Fi23Tab.fast.path.perm r48P, Fi23Tab.fast.path.perm_mem _ r48_vP⟩ with hh
  set g0 : Gp := ⟨Fi23Tab.fast.path.perm (cs ⟨48, by decide⟩), Fi23Tab.fast.path.perm_mem _ (hvc _)⟩
    with hg0
  have hconj : (MulAut.conj h⁻¹) g0 =
      ⟨Fi23Tab.fast.path.perm r48cs, Fi23Tab.fast.path.perm_mem _ r48_vcs⟩ := by
    apply Subtype.ext
    simp only [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    rw [r48_perm]
  have := card_centralizer_equiv (MulAut.conj h⁻¹) g0
  rw [hconj] at this
  rw [← this]
  exact r48_cent.trans r48_nprod.le

end CFSG.LeanEval.Ore.Fi23S.Asm
