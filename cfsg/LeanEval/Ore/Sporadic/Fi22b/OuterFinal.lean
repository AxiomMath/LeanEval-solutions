module

public import LeanEval.Ore.Sporadic.Fi22b.OuterMem
public import LeanEval.Ore.Sporadic.Fi22b.OuterCover

/-!
# Fi22:2: the outer cover from the 53 centraliser bounds

Given the centraliser bounds `centX_k` for the 53 outer representatives and the three
transporter-search non-conjugacy facts, every element of `fi22R \ fi22P` of order prime to 3 is
conjugate to one of the 19 representatives `xR3 j` (`3 ∤ ord`).
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Monster.B.Fischer

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- The outer representatives as elements of `fi22R`. -/
@[expose] noncomputable def xR (k : ℕ) : ↥fi22R := ⟨xr k, xr_mem_R k⟩

/-- The 19 classes with `3 ∤ ord`. -/
@[expose] def tail3 : List ℕ :=
  [0, 3, 5, 7, 8, 10, 11, 13, 16, 18, 23, 26, 28, 29, 30, 32, 35, 40, 52]

@[expose] noncomputable def xR3 (c : Fin 19) : ↥fi22R := xR (tail3.getD c 0)

@[expose] def finChk : Bool :=
  ((List.range 53).all fun k => decide ((xW.getD k []).count 0 % 2 = 1)) &&
  decide ((List.range 53).filter (fun k => !decide (3 ∣ xOrd.getD k 0)) = tail3) &&
  decide (tail3.length = 19) &&
  decide (64561751654400 ≤ ∑ k ∈ Finset.range 53, 129123503308800 / (2 * xB.getD k 0))

theorem finChk_true : finChk = true := by decide +kernel

theorem isConj_val {a b : ↥fi22R} (h : IsConj a b) : IsConj (a : P) (b : P) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨(c : P), congrArg Subtype.val hc⟩

theorem xR_not_mem {k : ℕ} (hk : k < 53) : (xR k : P) ∉ fi22P := by
  have h := finChk_true
  simp only [finChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact repXP_notmemP (h.1.1.1 k hk)

theorem outer_hcov
    (hcent : ∀ k < 53, Nat.card {h : fi22P // h.1 * xr k = xr k * h.1} ≤ xB.getD k 0)
    (h12 : ¬ IsConj (xR 1) (xR 2)) (h1013 : ¬ IsConj (xR 10) (xR 13))
    (h1214 : ¬ IsConj (xR 12) (xR 14)) :
    ∀ x : ↥fi22R, (x : P) ∉ fi22P → ¬ 3 ∣ orderOf (x : P) → ∃ c : Fin 19, IsConj (xR3 c) x := by
  have hfin := finChk_true
  simp only [finChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hfin
  obtain ⟨⟨⟨-, htail⟩, hlen⟩, hsum⟩ := hfin
  have hne : ∀ i j : Fin 53, i ≠ j → ¬ IsConj (xR i) (xR j) := by
    intro i j hij hc
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    by_cases hex : excPair i j = true
    · simp only [excPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
      rcases hex with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · rw [h1, h2] at hc; exact h12 hc
      · rw [h1, h2] at hc; exact h12 hc.symm
      · rw [h1, h2] at hc; exact h1013 hc
      · rw [h1, h2] at hc; exact h1013 hc.symm
      · rw [h1, h2] at hc; exact h1214 hc
      · rw [h1, h2] at hc; exact h1214 hc.symm
    · exact not_isConj_xr i.2 j.2 hij' (by simpa using hex) (isConj_val hc)
  have hcov := outer_cover_fi22R (ι := Fin 53) (fun k => xR k) (fun k => xB.getD k 0)
    (fun i => xR_not_mem i.2) hne (fun i => hcent i i.2) (by
      rw [Fin.sum_univ_eq_sum_range (fun k => 129123503308800 / (2 * xB.getD k 0)) 53]
      exact hsum)
  intro x hx h3
  obtain ⟨i, hi⟩ := hcov x hx
  have hord : orderOf (xr i) = orderOf (x : P) := orderOf_conj_eq (isConj_val hi)
  rw [orderOf_xr i.2] at hord
  have hmem : (i : ℕ) ∈ tail3 := by
    rw [← htail]
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact ⟨i.2, hord ▸ h3⟩
  obtain ⟨c, hc⟩ := List.mem_iff_get.1 hmem
  have h19 : tail3.length = 19 := hlen
  refine ⟨Fin.cast h19 c, ?_⟩
  have e : tail3.getD (Fin.cast h19 c : ℕ) 0 = i := by
    have hh : ((Fin.cast h19 c : Fin 19) : ℕ) = (c : ℕ) := rfl
    rw [hh, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c.2]
    simpa using hc
  unfold xR3
  rw [e]
  exact hi

end CFSG.LeanEval.Ore.Fi22S
