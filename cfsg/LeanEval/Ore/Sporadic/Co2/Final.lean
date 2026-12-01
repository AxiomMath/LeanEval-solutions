module

public import LeanEval.Ore.Sporadic.Co2.Collect

/-!
# Final assembly of the 60-class data for `Co2`
-/

public section

set_option maxRecDepth 400000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

namespace CFSG.LeanEval.Ore.Co2M.Collect

open CFSG.Sporadic.SmallF2

/-- The pairs of classes that signatures cannot separate (0-based indices). -/
@[expose] def isHard (i j : Fin 60) : Bool :=
  [(1, 2), (2, 1), (21, 22), (22, 21), (23, 24), (24, 23), (53, 54), (54, 53)].contains (i.val, j.val)

theorem hc_pos : ∀ i : Fin 60, 0 < cvals.getD i 0 := by decide +kernel

theorem hsum_ok : 42305421312000 ≤ ∑ i : Fin 60, 42305421312000 / cvals.getD i 0 := by
  decide +kernel

theorem hsigne : ∀ i j : Fin 60, i ≠ j → isHard i j = false → sigs.getD i [] ≠ sigs.getD j [] := by
  decide +kernel

theorem hard_cases : ∀ i j : Fin 60, isHard i j = true →
    (i = ⟨1, by norm_num⟩ ∧ j = ⟨2, by norm_num⟩) ∨ (i = ⟨2, by norm_num⟩ ∧ j = ⟨1, by norm_num⟩) ∨
    (i = ⟨21, by norm_num⟩ ∧ j = ⟨22, by norm_num⟩) ∨ (i = ⟨22, by norm_num⟩ ∧ j = ⟨21, by norm_num⟩) ∨
    (i = ⟨23, by norm_num⟩ ∧ j = ⟨24, by norm_num⟩) ∨ (i = ⟨24, by norm_num⟩ ∧ j = ⟨23, by norm_num⟩) ∨
    (i = ⟨53, by norm_num⟩ ∧ j = ⟨54, by norm_num⟩) ∨ (i = ⟨54, by norm_num⟩ ∧ j = ⟨53, by norm_num⟩) := by
  decide +kernel

noncomputable def rr (i : Fin 60) : J DD := Classical.choose (cls_spec i)

theorem rr_spec (i : Fin 60) : RepL DD (evalWL DD (rwords.getD i [])) (rr i) ∧
    Nat.card ↥(Subgroup.centralizer ({rr i} : Set (J DD))) ≤ cvals.getD i 0 ∧
    rr i ∈ commutatorSet (J DD) ∧ sigS DD (Y0of Std.cd0) (rr i) = sigs.getD i [] := by
  have h : RepL DD (evalWL DD (co2RepWord i)) (rr i) ∧
      Nat.card ↥(Subgroup.centralizer ({rr i} : Set (J DD))) ≤ cvals.getD i 0 ∧
      rr i ∈ commutatorSet (J DD) ∧ sigS DD (Y0of Std.cd0) (rr i) = sigs.getD i [] :=
    Classical.choose_spec (cls_spec i)
  have e : co2RepWord i = rwords.getD i [] := by simp only [co2RepWord, rwords_eq]
  rw [e] at h
  exact h

theorem rr_conj_ne : ∀ i j : Fin 60, i ≠ j → ¬ IsConj (rr i) (rr j) := by
  intro i j hij hconj
  by_cases hh : isHard i j = true
  · have hr : ∀ k : Fin 60, RepL DD (evalWL DD (rwords.getD k [])) (rr k) := fun k => (rr_spec k).1
    rcases hard_cases i j hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact P02_03.notConj _ _ (hr ⟨1, by norm_num⟩) (hr ⟨2, by norm_num⟩) hconj
    · exact P02_03.notConj _ _ (hr ⟨1, by norm_num⟩) (hr ⟨2, by norm_num⟩) hconj.symm
    · exact P22_23.notConj _ _ (hr ⟨21, by norm_num⟩) (hr ⟨22, by norm_num⟩) hconj
    · exact P22_23.notConj _ _ (hr ⟨21, by norm_num⟩) (hr ⟨22, by norm_num⟩) hconj.symm
    · exact P24_25.notConj _ _ (hr ⟨23, by norm_num⟩) (hr ⟨24, by norm_num⟩) hconj
    · exact P24_25.notConj _ _ (hr ⟨23, by norm_num⟩) (hr ⟨24, by norm_num⟩) hconj.symm
    · exact P54_55.notConj _ _ (hr ⟨53, by norm_num⟩) (hr ⟨54, by norm_num⟩) hconj
    · exact P54_55.notConj _ _ (hr ⟨53, by norm_num⟩) (hr ⟨54, by norm_num⟩) hconj.symm
  · have hh' : isHard i j = false := by simpa using hh
    have := sigS_conj (Y0_nodup hBD (Std.hlev 0 (by norm_num))) (Y0_inv hBD (Std.hlev 0 (by norm_num)) Std.CF) hconj
    rw [(rr_spec i).2.2.2, (rr_spec j).2.2.2] at this
    exact hsigne i j hij hh' this

theorem co2_class_data_J :
    ∃ (r : Fin 60 → J DD) (c : Fin 60 → ℕ), (∀ i, 0 < c i) ∧
      (∀ i, Nat.card ↥(Subgroup.centralizer ({r i} : Set (J DD))) ≤ c i) ∧
      (∀ i j, i ≠ j → ¬ IsConj (r i) (r j)) ∧
      42305421312000 ≤ ∑ i, 42305421312000 / c i ∧ (∀ i, r i ∈ commutatorSet (J DD)) :=
  ⟨rr, fun i => cvals.getD i 0, hc_pos, fun i => (rr_spec i).2.1, rr_conj_ne, hsum_ok,
    fun i => (rr_spec i).2.2.1⟩

end CFSG.LeanEval.Ore.Co2M.Collect
