module

public import LeanEval.Ore.Sporadic.BFive.WitDef
public import LeanEval.Ore.Sporadic.BFive.WitTab0
public import LeanEval.Ore.Sporadic.BFive.WitTab1
public import LeanEval.Ore.Sporadic.BFive.WitTab2
public import LeanEval.Ore.Sporadic.BFive.WitTab3
public import LeanEval.Ore.Sporadic.MFive.Cover
public import Certificates.Certificate13624
public import Certificates.Certificate13625
public import CFSG.RankThree.OddKernel.SporadicKernelRestrictionB

/-!
# Every 5-element of the Baby Monster is a commutator

The 16 witness chunks `witL0`–`witL15` (`WitTab*`) cover all `5^6 = 15625` elements of the Sylow
5-subgroup `P` in the pc model (`wit_all`); `comm_of_wit` turns each row into a commutator in `B`
(`sylow5_comm`).  Since every 5-subgroup is conjugate into `P` (Sylow) and `5^6 ∥ |B|`, we obtain
`B_five_power`: every element of `B` of 5-power order lies in `commutatorSet B`.
-/

public section

namespace CFSG.KC.BM.PcFive

/-- A chunk-wise verified witness list gives a witness for each index it covers. -/
theorem cover {L : List (ℕ × ℕ × ℕ)} (lo : ℕ) (hok : wChunkOK lo L = true) {n : ℕ}
    (hlen : L.length = n) (y : ℕ) (h1 : lo ≤ y) (h2 : y < lo + n) :
    ∃ c k zi, c < 2 ∧ witCheck y c k zi = true := by
  obtain ⟨c, k, zi, hc, hw⟩ := wChunkOK_spec L lo hok (y - lo) (by omega)
  exact ⟨c, k, zi, hc, by rwa [show lo + (y - lo) = y by omega] at hw⟩

/-- Every index `y < 15625` of the pc model has a verified commutator witness. -/
theorem wit_all : ∀ y < 15625, ∃ c k zi, c < 2 ∧ witCheck y c k zi = true := by
  intro y hy
  have hj : y / 1000 < 16 := by omega
  have hr : y / 1000 = 0 ∨ y / 1000 = 1 ∨ y / 1000 = 2 ∨ y / 1000 = 3 ∨ y / 1000 = 4 ∨
      y / 1000 = 5 ∨ y / 1000 = 6 ∨ y / 1000 = 7 ∨ y / 1000 = 8 ∨ y / 1000 = 9 ∨ y / 1000 = 10 ∨
      y / 1000 = 11 ∨ y / 1000 = 12 ∨ y / 1000 = 13 ∨ y / 1000 = 14 ∨ y / 1000 = 15 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact cover 0 witL0_ok witL0_len y (by omega) (by omega)
  · exact cover 1000 witL1_ok witL1_len y (by omega) (by omega)
  · exact cover 2000 witL2_ok witL2_len y (by omega) (by omega)
  · exact cover 3000 witL3_ok witL3_len y (by omega) (by omega)
  · exact cover 4000 witL4_ok witL4_len y (by omega) (by omega)
  · exact cover 5000 witL5_ok witL5_len y (by omega) (by omega)
  · exact cover 6000 witL6_ok witL6_len y (by omega) (by omega)
  · exact cover 7000 witL7_ok witL7_len y (by omega) (by omega)
  · exact cover 8000 witL8_ok witL8_len y (by omega) (by omega)
  · exact cover 9000 witL9_ok witL9_len y (by omega) (by omega)
  · exact cover 10000 witL10_ok witL10_len y (by omega) (by omega)
  · exact cover 11000 witL11_ok witL11_len y (by omega) (by omega)
  · exact cover 12000 witL12_ok witL12_len y (by omega) (by omega)
  · exact cover 13000 witL13_ok witL13_len y (by omega) (by omega)
  · exact cover 14000 witL14_ok witL14_len y (by omega) (by omega)
  · exact cover 15000 witL15_ok witL15_len y (by omega) (by omega)

end CFSG.KC.BM.PcFive

namespace CFSG.LeanEval.Ore.BFive

open CFSG.KC.BM.PcFive CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.Monster.B.Pinned

/-- every element of the Sylow 5-subgroup `P = PSub xFive` of `B` is a commutator -/
theorem sylow5_comm : ∀ y ∈ PSub xFive (qW xFive hFive), y ∈ commutatorSet B := by
  obtain ⟨R, F⟩ := Certificates.certificate13625
  obtain ⟨-, hφ⟩ := Certificates.certificate13624
  intro y hy
  obtain ⟨i, hi, rfl⟩ := mem_P_psi R.pcHyp hφ hy
  obtain ⟨c, k, zi, hc, hw⟩ := wit_all i hi
  refine comm_of_wit R.pcHyp hφ (fun j hj => ⟨_, F.2.2.2.1 j hj⟩) (witWord c) ?_ k zi i hw
  intro j hj
  have : c = 0 ∨ c = 1 := by omega
  rcases this with rfl | rfl <;> simp [witWord] at hj <;> omega

/-- Every element of 5-power order of the Baby Monster is a commutator. -/
theorem B_five_power (g : B) (hg : ∃ k : ℕ, orderOf g = 5 ^ k) : g ∈ commutatorSet B := by
  obtain ⟨R, F⟩ := Certificates.certificate13625
  obtain ⟨-, hφ⟩ := Certificates.certificate13624
  have hfin : Finite B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  have hcard : Nat.card B = 5 ^ 6 * 265906014798491276235365154816 := by
    rw [CFSG.RankThree.OddKernel.card_B_eq]
    norm_num
  have hm : ¬ 5 ∣ 265906014798491276235365154816 := by norm_num
  obtain ⟨k, hk⟩ := hg
  have hpg : IsPGroup 5 (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
  exact CFSG.LeanEval.Ore.isPGroup_mem_commutatorSet (by norm_num) _ (card_P R.pcHyp R.z1)
    hcard hm sylow5_comm hpg

end CFSG.LeanEval.Ore.BFive
