module

public import LeanEval.Ore.Sporadic.HN5b.Rep5
public import CFSG.Certificates.Kernel.YModel.SchSem
import Mathlib.Tactic.IntervalCases

/-! Reachability of all lanes from lane `0` by the permutations `α, β` (closure iteration). -/

public section

namespace Om

open CFSG.KC CFSG.KC.Loop CFSG.KC.Benes CFSG.KC.YModel CFSG.KC.YModel.Sch CFSG.KC.MonsterConv.Perm

theorem strictN_eq3 (y : Nat) (k : Nat → Nat) : strictN y k = k y := by cases y <;> rfl

theorem reachFold_succ (L k Ra Rb D : Nat) :
    reachFold L k Ra Rb (D + 1) = reachStep L k Ra Rb (reachFold L k Ra Rb D) := by
  show strictN (reachFold L k Ra Rb D) (fun M => reachStep L k Ra Rb M) = _
  rw [strictN_eq3]

theorem testBit_net1 {L k N : Nat} (hL : L = 2 ^ k) (hv : StagesValid k N) (M : Nat) {r : Nat} (hr : r < L) :
    (netApply k L (repU L 1) N M).testBit r = M.testBit (benesPerm k N r) := by
  subst hL
  have := (testBit_netApply (k := k) (W := 2 ^ k) (P := 1) rfl hv M).1 0 (by omega) r hr
  simpa using this

theorem net1_step {L k N n : Nat} (hL : L = 2 ^ k) (hG : Good k n N) {M : Nat} {P : Nat → Prop}
    (hM : ∀ i, M.testBit i = true → i < n ∧ P i) (hP : ∀ i, i < n → P i → P (benesPerm k N i))
    {i : Nat} (hi : (netApply k L (repU L 1) (netRev k N) M).testBit i = true) : i < n ∧ P i := by
  by_cases hiL : i < L
  · rw [testBit_net1 hL (stagesValid_netRev hG.2.1) M hiL, benesPerm_netRev] at hi
    obtain ⟨hj, hPj⟩ := hM _ hi
    have e : benesPerm k N (benesInv k N i) = i := benesPerm_benesInv hG.2.1 i
    refine ⟨?_, ?_⟩
    · have := hG.lt hj
      rwa [e] at this
    · have := hP _ hj hPj
      rwa [e] at this
  · have hv := stagesValid_netRev hG.2.1
    have h2 := ((testBit_netApply (k := k) (W := 2 ^ k) (P := 1) rfl hv M).2 i (by
      rw [Nat.mul_one]; subst hL; omega))
    rw [hL] at hi
    rw [h2] at hi
    exact hM i hi

/-- soundness of the closure iteration -/
theorem reach_sound {L k Na Nb n : Nat} (hL : L = 2 ^ k) (hna : Good k n Na) (hnb : Good k n Nb)
    {P : Nat → Prop} (P0 : P 0) (hn : 0 < n)
    (hα : ∀ i, i < n → P i → P (benesPerm k Na i)) (hβ : ∀ i, i < n → P i → P (benesPerm k Nb i))
    (D : Nat) :
    ∀ i, (reachFold L k (netRev k Na) (netRev k Nb) D).testBit i = true → i < n ∧ P i := by
  induction D with
  | zero =>
    intro i hi
    have : i = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.1 hi
    subst this
    exact ⟨hn, P0⟩
  | succ D ih =>
    intro i hi
    rw [reachFold_succ] at hi
    unfold reachStep at hi
    have hl : ∀ a b : Nat, Nat.lor a b = a ||| b := fun _ _ => rfl
    simp only [hl, Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with (h | h) | h
    · exact ih i h
    · exact net1_step hL hna ih hα h
    · exact net1_step hL hnb ih hβ h

end Om
