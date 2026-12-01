module

public import LeanEval.Ore.Sporadic.Co3.TsCheck
public import LeanEval.Ore.Sporadic.Co3.Chain

/-! # Co₃: facts extracted from the transversal checks

Turns the boolean checks `tsOK` into usable facts: each stored transversal pair is the evaluation of its word, a genuine element of `co3P`, fixes the first `i` base points, and the images of the `i`-th base point are distinct.
-/

public section

namespace CFSG.LeanEval.Ore.Co3S

open CFSG.Certificates CFSG.Sporadic.Schreier.Co3 CFSG.LeanEval.Ore.Sporadic

/-- Orbit sizes of the stabiliser chain. -/
@[expose] def NN : List ℕ := [276, 275, 112, 81, 20, 18, 2]

theorem tsOK_all (i : ℕ) (hi : i < 7) : tsOK i (NN.getD i 0) = true := by
  interval_cases i
  exacts [tsOK0, tsOK1, tsOK2, tsOK3, tsOK4, tsOK5, tsOK6]

theorem tsOK_facts {i N : ℕ} (h : tsOK i N = true) :
    (TsLit i).length = N ∧
    (∀ pr ∈ TsLit i, ∃ w ∈ TsWords i, ev9 w = pr.1 ∧ ev9 (invW w) = pr.2 ∧
      mc pr.1 pr.2 = idC ∧ ∀ j < i, dg pr.1 j = j) ∧
    ((TsLit i).map fun p => dg p.1 i).Nodup := by
  unfold tsOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨hlen, hN⟩, hall⟩, hnd⟩ := h
  refine ⟨hN, fun pr hpr => ?_, hnd⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hpr
  have hidx' : idx < (TsWords i).length := by omega
  have hmem : ((TsWords i)[idx], (TsLit i)[idx]) ∈ (TsWords i).zip (TsLit i) := by
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp [List.length_zip]; omega, by simp⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hall _ hmem
  exact ⟨_, List.getElem_mem hidx', h1, h2, h3, fun j hj => h4 j hj⟩

theorem ts_elem {i : ℕ} (hi : i < 7) :
    ∀ pr ∈ TsLit i, ∃ τ ∈ co3P, PR pr.1 τ ∧ PR pr.2 τ⁻¹ ∧ ∀ j < i, app τ j = j := by
  intro pr hpr
  obtain ⟨-, hf, -⟩ := tsOK_facts (tsOK_all i hi)
  obtain ⟨w, -, hw1, hw2, hw3, hw4⟩ := hf pr hpr
  have p1 : PR pr.1 (ev lt w) := hw1 ▸ ev9_pr w
  have p2 : PR pr.2 (ev lt (invW w)) := hw2 ▸ ev9_pr (invW w)
  have p3 : PR idC (ev lt w * ev lt (invW w)) := hw3 ▸ mc_pr p1 p2
  have e : ev lt w * ev lt (invW w) = 1 := pr_unique p3 idC_pr
  have hinv : ev lt (invW w) = (ev lt w)⁻¹ := eq_inv_of_mul_eq_one_right e
  refine ⟨ev lt w, ev_mem co3P lt lt_mem w, p1, hinv ▸ p2, fun j hj => ?_⟩
  rw [← dg_pr p1 (by omega)]
  exact hw4 j hj

end CFSG.LeanEval.Ore.Co3S
