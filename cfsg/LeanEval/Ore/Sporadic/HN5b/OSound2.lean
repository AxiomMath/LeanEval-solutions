module

public import LeanEval.Ore.Sporadic.HN5b.OSound1

/-! The checked facts about the keys `x_j(r) = xv L (Kc j) r`. -/

public section

namespace Om

open CFSG.KC CFSG.KC.Loop CFSG.KC.Benes CFSG.KC.YModel CFSG.KC.YModel.Sch CFSG.KC.MonsterConv.Perm

/-- bit `b` of the key coordinate (from the value) -/
theorem plane_bit_of_xv {L X b r : Nat} (hb : b < 3) (hr : r < L) :
    (pln L X b).testBit r = decide (xv L X r / 2 ^ b % 2 = 1) := by
  have := bin3_sound (L := L) (X := X) b hb r
  simpa [hr] using this

theorem key_inj_of_sort {L k Nt n c : Nat} (hL : L = 2 ^ k) (hG : Good k n Nt) {Kc : Nat → Nat}
    {Tsel : Nat → Nat}
    (hsort : sortOK L k Nt (ystack L (fun t => Kc (Tsel t)) (3 * c)) (3 * c) n = true) {r s : Nat}
    (hr : r < n) (hs : s < n)
    (h : ∀ t, t < c → xv L (Kc (Tsel t)) r = xv L (Kc (Tsel t)) s) : r = s := by
  have hnL : n ≤ L := by have := hG.1; rw [hL]; exact this
  refine sorted_inj hL hG hsort hr hs (Pv_congr (3 * c) fun i hi => ?_)
  have hrL : r < L := by omega
  have hsL : s < L := by omega
  rw [pln_testBit hrL, pln_testBit hsL, ystack_bit L (fun t => Kc (Tsel t)) (3 * c) i hi r hrL,
    ystack_bit L (fun t => Kc (Tsel t)) (3 * c) i hi s hsL,
    plane_bit_of_xv (by omega) hrL, plane_bit_of_xv (by omega) hsL, h (i / 3) (by omega)]

theorem matvec_facts {L k Na n : Nat} (hL : L = 2 ^ k) (hG : Good k n Na) {Kc : Nat → Nat}
    {c : Nat → Nat → Nat} (hc : ∀ j, j < 133 → ∀ i, i < 133 → c j i < 5)
    (hvalid : ∀ j, j < 133 → validOK L (Kc j) = true)
    (hrow : ∀ j, j < 133 → rowOK L k Na c Kc 133 j = true) :
    ∀ r, r < n → ∀ j, j < 133 →
      (∑ i ∈ Finset.range 133, c j i * xv L (Kc i) r) % 5 = xv L (Kc j) (benesPerm k Na r) := by
  intro r hr j hj
  have hnL : n ≤ L := by have := hG.1; rw [hL]; exact this
  exact rowOK_sound hL hG.2.1 hj (fun i hi => hc j hj i hi) (fun i hi => valid_sound (hvalid i hi))
    (fun i hi => bin3_sound) (hrow j hj) r (by omega)

end Om
