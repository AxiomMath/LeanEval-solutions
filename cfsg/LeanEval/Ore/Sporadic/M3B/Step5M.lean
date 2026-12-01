module

public import LeanEval.Ore.Sporadic.M3B.Step5
public import LeanEval.Ore.Sporadic.M3B.ConjA
public import LeanEval.Ore.Sporadic.M3B.P16.HNK
public import LeanEval.Ore.Sporadic.M3B.P16.HN3
public import LeanEval.Ore.Sporadic.M3B.P16.Dec
public import CFSG.CGT.A8S.TopPerm

/-!
# M3B P16 (parts (1), (2)): `C_M(aH0) = ⟨aH0⟩ × K` with `K ≅ HN`, `tbw ∈ K`, and `|C_K(tbw)|`

`K = C(uH0) ∩ C(aH0)`.  Given `h2A : |C(uH0)| = 2 |B|` (`uH0` is a 2A involution), `K ≃* HN`
(`hn_iso_Gmat`), `|C(aH0)| ≤ 5 |HN|` (`centFiveA_Gmat`), hence `hdec`; `tbw ∈ K` since `uH0, aH0 ∈ H0`
centralise `tbw`; and `|K ∩ C(tbw)| ∈ {29160, 544320}` from the HN data.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Monster.Generated CFSG.Monster.B.Pinned
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Blueprint CFSG.Open
  CFSG.Monster.Existence

/-- the HN subgroup `K = C(uH0) ∩ C(aH0)` of `C(aH0)` -/
@[expose] noncomputable def KH : Subgroup Gmat :=
  Subgroup.centralizer ({uH0} : Set Gmat) ⊓ Subgroup.centralizer ({aH0} : Set Gmat)

theorem KH_le : KH ≤ Subgroup.centralizer ({aH0} : Set Gmat) := inf_le_right

theorem uH0_order (hB : Bridge) : orderOf uH0 = 2 :=
  orderOf_eq_prime uH0_sq (uH0_ne_one hB)

theorem aH0_not_mem_KH (hB : Bridge) : aH0 ∉ KH := by
  intro h
  have h1 := Subgroup.mem_centralizer_singleton_iff.mp h.1
  have e : aH0 = aH0⁻¹ := by
    calc aH0 = uH0 * aH0 * uH0⁻¹ := by rw [← h1]; group
      _ = aH0⁻¹ := uH0_conj_aH0
  have h2 : aH0 ^ 2 = 1 := by
    calc aH0 ^ 2 = aH0 * aH0 := pow_two _
      _ = aH0 * aH0⁻¹ := by rw [← e]
      _ = 1 := mul_inv_cancel _
  have := orderOf_dvd_of_pow_eq_one h2
  rw [orderOf_aH0 hB] at this
  omega

theorem tbw_mem_KH (hB : Bridge) : tbw ∈ KH := by
  have hu := Subgroup.mem_centralizer_singleton_iff.mp (uH0_mem hB).2
  have ha := Subgroup.mem_centralizer_singleton_iff.mp (aH0_mem hB).2
  exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr hu.symm,
    Subgroup.mem_centralizer_singleton_iff.mpr ha.symm⟩

theorem KH_iso (hB : Bridge) (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) =
    2 * monsterBabyOrder) : Nonempty (↥KH ≃* NativeSporadic.HN) :=
  P16.hn_iso_Gmat (orderOf_aH0 hB) (uH0_order hB) h2A uH0_conj_aH0

theorem card_KH (hB : Bridge) (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) =
    2 * monsterBabyOrder) : Nat.card ↥KH = 273030912000000 := by
  obtain ⟨e⟩ := KH_iso hB h2A
  rw [Nat.card_congr e.toEquiv]
  exact CFSG.Sporadic.HN.card_HN

/-- `|C(aH0)| ≤ 5 |K|` -/
theorem card_cent_aH0_le (hB : Bridge) (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) =
    2 * monsterBabyOrder) :
    Nat.card ↥(Subgroup.centralizer ({aH0} : Set Gmat)) ≤ 5 * Nat.card ↥KH := by
  rw [card_KH hB h2A]
  exact P16.centFiveA_Gmat aH0 (orderOf_aH0 hB) (aH0_invertedByTwoA hB h2A)

/-- hypothesis (1) of `step5`: `C(aH0) = ⟨aH0⟩ K` -/
theorem hdec_KH (hB : Bridge) (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) =
    2 * monsterBabyOrder) :
    ∀ g ∈ Subgroup.centralizer ({aH0} : Set Gmat), ∃ i : ℕ, ∃ k ∈ KH, g = aH0 ^ i * k := by
  haveI := CFSG.Monster.Generated.finite_Gmat
  exact hdec_of_card (orderOf_aH0 hB) (aH0_not_mem_KH hB) KH_le (card_cent_aH0_le hB h2A)

/-- hypothesis (2) of `step5`: `|K ∩ C(tbw)| ∈ {29160, 544320}` -/
theorem hdat_KH (hB : Bridge) (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) =
    2 * monsterBabyOrder) :
    Nat.card ↥(KH ⊓ Subgroup.centralizer ({tbw} : Set Gmat)) = 29160 ∨
      Nat.card ↥(KH ⊓ Subgroup.centralizer ({tbw} : Set Gmat)) = 544320 := by
  obtain ⟨e⟩ := KH_iso hB h2A
  have hx : orderOf (⟨tbw, tbw_mem_KH hB⟩ : ↥KH) = 3 := by
    rw [Subgroup.orderOf_mk]; exact tbCommData.orderOf_z
  have := @P16.cent_of_equiv ↥KH NativeSporadic.HN inferInstance
    (inferInstance : Group NativeSporadic.HN) e ⟨tbw, tbw_mem_KH hB⟩
    (fun n => n = 544320 ∨ n = 29160) (fun y hy => P16.hn_three_cent y hy) hx
  rw [CFSG.CGT.A8S.Perm8.card_centralizer_subtype KH ⟨tbw, tbw_mem_KH hB⟩] at this
  exact this.symm

end CFSG.LeanEval.Ore.M3B
