module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.ClaimParts

/-!
# Kernel-checked description of a list of positive roots by height (certified executable model, WP3)
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley

variable {τ : Tag}

/-- `L` is exactly the list of positive roots of height in `[lo, hi]`. -/
@[expose] def checkRoots (τ : Tag) (L : List (Fin τ.rank → ℤ)) (lo hi : ℤ) : Bool :=
  (rts τ).all (fun γ => (((List.finRange τ.rank).all fun j => decide (0 ≤ γ j)) &&
      decide (lo ≤ htC γ) && decide (htC γ ≤ hi)) == L.contains γ) &&
    L.all (fun γ => (rts τ).contains γ)

theorem mem_of_checkRoots {L : List (Fin τ.rank → ℤ)} {lo hi : ℤ} (h : checkRoots τ L lo hi = true)
    (γ : Fin τ.rank → ℤ) :
    γ ∈ L ↔ IsRoot τ γ ∧ (∀ j, 0 ≤ γ j) ∧ lo ≤ height γ ∧ height γ ≤ hi := by
  simp only [checkRoots, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨h1, h2⟩ := h
  rw [height_eq_htC]
  constructor
  · intro hγ
    have hr := (mem_rts_iff τ).1 (h2 γ hγ)
    have := h1 γ ((mem_rts_iff τ).2 hr)
    have hc : (((List.finRange τ.rank).all fun j => decide (0 ≤ γ j)) && decide (lo ≤ htC γ) &&
        decide (htC γ ≤ hi)) = true := by rw [this]; simpa using hγ
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
      true_implies] at hc
    exact ⟨hr, hc.1.1, hc.1.2, hc.2⟩
  · rintro ⟨hr, hnn, hlo, hhi⟩
    have := h1 γ ((mem_rts_iff τ).2 hr)
    have hc : (((List.finRange τ.rank).all fun j => decide (0 ≤ γ j)) && decide (lo ≤ htC γ) &&
        decide (htC γ ≤ hi)) = true := by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
        true_implies]
      exact ⟨⟨hnn, hlo⟩, hhi⟩
    rw [hc] at this
    simpa using this.symm

theorem nzb_of_height (L : List (Fin τ.rank → ℤ)) (cm m : ℕ)
    (hcm : (List.range L.length).all (fun j =>
      decide (htC (L.getD j 0) = (m : ℤ)) == decide (j < cm)) = true)
    (cs : List (ZMod 3)) (hlen : cs.length = L.length)
    (hnz : ∃ j < L.length, height (L.getD j 0) = (m : ℤ) ∧ cs[j]? ≠ some 0) :
    nzb cm cs = true := by
  obtain ⟨j, hj, hh, hc⟩ := hnz
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_decide] at hcm
  have hjc : j < cm := (hcm j hj).1 (by rw [← height_eq_htC]; exact hh)
  have hjl : j < cs.length := by omega
  rw [List.getElem?_eq_getElem hjl] at hc
  have hne : cs[j] ≠ 0 := fun h => hc (by rw [h])
  simp only [nzb, List.any_eq_true, decide_eq_true_eq]
  exact ⟨cs[j], List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩, hne⟩

end CFSG.LeanEval.Ore.ExcResidue.RM
