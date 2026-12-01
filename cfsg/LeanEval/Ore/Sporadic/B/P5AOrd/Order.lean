module

public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAWitness
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAInputs
public import LeanEval.Ore.Sporadic.B.P5AOrd.Fact

/-!
# `gTwoM ^ 5` has order 14 in `B`

`gTwoM` (with `sFiveA = gTwoM ^ 14`) has order 70. Hence `gTwoM ^ 5 ∈ C(sFiveA)` has order 14, so
`C(sFiveA)` has an element outside `⟨sFiveA⟩ E` (`E ≃* HS` has no element of order 14).
-/

public section

namespace CFSG.LeanEval.Ore.P5AOrd

open CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Monster.B.Primes.Native
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.Native

theorem prog_eq : prog = max15Prog () ++ [.pwr 5 2 11, .pwr 10 2 12, .pwr 35 2 13, .pwr 70 2 14] := rfl

theorem foldl_pwr_two {G : Type*} [Group G] (l : List Ins) (r : ℕ → G)
    (h : ∀ ins ∈ l, ∃ e i k, ins = Ins.pwr e i k ∧ k ≠ 2) :
    l.foldl insStepG r 2 = r 2 := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨e, i, k, rfl, hk⟩ := h x (by simp)
    rw [List.foldl_cons, ih _ (fun y hy => h y (by simp [hy]))]
    simp [insStepG, Function.update_of_ne (Ne.symm hk)]

theorem runG_prog_two : runG prog bA₁ bA₂ 2 = gTwoM := by
  rw [prog_eq, gTwoM, runG, runG, List.foldl_append]
  exact foldl_pwr_two _ _ (by
    intro ins hins
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, rfl, by norm_num⟩)

theorem gTwoM_facts : gTwoM ^ 70 = 1 ∧ gTwoM ^ 35 ≠ 1 ∧ gTwoM ^ 10 ≠ 1 := by
  have hR := bMat_runG_of_regsOK (CertificateChecks.KernelBM.genA₁_eq_stripMat)
    (CertificateChecks.KernelBM.genA₂_eq_stripMat) regs_ok
  have vG : bMat gTwoM = CFSG.KC.BM.stripMat CFSG.KC.BM.P5AOrd.G2 := by
    rw [← runG_prog_two]; exact hR 0 (by norm_num)
  obtain ⟨h70, h35, h10⟩ := facts
  refine ⟨pow_of_bMat (by rw [vG]; exact h70), ?_, ?_⟩
  · intro h; exact h35 (by rw [← vG, ← map_pow, h, map_one])
  · intro h; exact h10 (by rw [← vG, ← map_pow, h, map_one])

theorem orderOf_gTwoM_pow_five : orderOf (gTwoM ^ 5) = 14 := by
  obtain ⟨h70, h35, h10⟩ := gTwoM_facts
  have hd : orderOf (gTwoM ^ 5) ∣ 14 := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul]; exact h70
  have h2 : ¬ orderOf (gTwoM ^ 5) ∣ 2 := fun h => h10 (by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul] at h; exact h)
  have h7 : ¬ orderOf (gTwoM ^ 5) ∣ 7 := fun h => h35 (by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul] at h; exact h)
  have : orderOf (gTwoM ^ 5) ∈ Nat.divisors 14 := by simp [hd]
  rw [show Nat.divisors 14 = {1, 2, 7, 14} from by decide] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h | h
  · exact absurd (by rw [h]; norm_num) h2
  · exact absurd (by rw [h]) h2
  · exact absurd (by rw [h]) h7
  · exact h

theorem gTwoM_pow_five_mem_centralizer :
    gTwoM ^ 5 ∈ Subgroup.centralizer ({sFiveA} : Set CFSG.Blueprint.NativeSporadic.B) := by
  rw [Subgroup.mem_centralizer_singleton_iff, sFiveA]
  exact (Commute.pow_pow_self _ _ _).eq.symm

end CFSG.LeanEval.Ore.P5AOrd
