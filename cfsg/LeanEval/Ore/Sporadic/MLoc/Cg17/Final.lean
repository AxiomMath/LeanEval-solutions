module

public import LeanEval.Ore.Sporadic.MLoc.Cg17.Group
public import LeanEval.Ore.Sporadic.MLoc.CgCommon

/-!
# `CgLp 17 {17, 34}` from the data `Y, R, S`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint CFSG.Open
  CFSG.LeanEval.Ore.M.Cg17

/-- **`CgLp 17 {17, 34}`** from the word data `Y, R, S` and the `B`-level bound -/
theorem cgLp17_of_data [Finite NativeSporadic.B] (h0 : CgL0)
    (hB : ∀ s : NativeSporadic.B, orderOf s = 17 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 68)
    {Y R S : Gmat} (hY : Y ^ 17 = 1) (hY1 : Y ≠ 1) (hR2 : R * R = tGmat) (hS2 : S * S = 1)
    (hYR : Y * R = R * Y) (hYS : Y * S = S * Y) (hSR : S * R = R * tGmat * S) :
    CgLp 17 {17, 34} := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hYo : orderOf Y = 17 := orderOf_eq_prime hY hY1
  have hYt : Y * tGmat = tGmat * Y := by
    rw [← hR2, ← mul_assoc, hYR, mul_assoc, hYR, ← mul_assoc]
  have hcard : Nat.card (cent tGmat) = 2 * monsterBabyOrder := h0
  have hdvd : 17 ∣ Nat.card (cent tGmat) := by rw [hcard]; norm_num [monsterBabyOrder]
  have hnd : ¬ 17 ^ 2 ∣ Nat.card (cent tGmat) := by rw [hcard]; norm_num [monsterBabyOrder]
  have hC : Nat.card ↥(Subgroup.centralizer ({tGmat} : Set Gmat) ⊓
      Subgroup.centralizer ({Y} : Set Gmat) : Subgroup Gmat) ≤ 136 :=
    card_cent_inf_le (by norm_num) (by norm_num) hB hYo hYt
  have key := cover17 (t := tGmat) hYo hR2 tGmat_sq tGmat_ne_one hS2 hSR hYR hYS hC
  intro g hCand hd
  obtain ⟨hg, -, -, hnc⟩ := hCand
  obtain ⟨d, hdC, hdm⟩ := exists_conj_into_cent (by norm_num) hdvd hnd hYo hYt hg hd
  have hdt : d * tGmat = tGmat * d := (Subgroup.mem_centralizer_singleton_iff.1 hdC)
  have ho : orderOf (d * g * d⁻¹) = orderOf g := orderOf_injective (MulAut.conj d).toMonoidHom
    (MulAut.conj d).injective g
  have h17 : 17 ∣ orderOf (d * g * d⁻¹) := by rw [ho]; exact hd
  rcases key _ hdm h17 with h | h | ⟨w, hw⟩
  · simp [← ho, h]
  · simp [← ho, h]
  · exact absurd (isConj_of_witness hdt hw) hnc

end CFSG.LeanEval.Ore.M
