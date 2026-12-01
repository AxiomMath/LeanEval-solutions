module

public import LeanEval.Ore.Sporadic.MLoc.Cg13.Group
public import LeanEval.Ore.Sporadic.MLoc.CgCommon

/-!
# `CgLp 13 {13, 26, 104}` from the data `Y, A, B, E`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Blueprint CFSG.Open
  CFSG.LeanEval.Ore.M.Cg13

/-- a candidate of order divisible by 3 has order 27 or 54 (`CgL3root`, `CgL3B`) -/
theorem cand_three (h3r : CgL3root) (h3B : CgL3B) {g : Gmat} (hC : CgCand g) (h3 : 3 ∣ orderOf g) :
    orderOf g = 27 ∨ orderOf g = 54 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨hm, ho, h1⟩ := root_spec (by norm_num : (3 : ℕ).Prime) h3
  have hyC : g ^ (orderOf g / 3) ∈ Subgroup.centralizer ({tGmat} : Set Gmat) :=
    Subgroup.pow_mem _ hC.1 _
  rcases h3r _ hyC ho with h | h
  · exact absurd ⟨_, hm, h1, Or.inl h⟩ hC.2.2.1
  · exact h3B g hC _ hm ho h

/-- a candidate of order divisible by `3` has order prime to `13` (a consequence of `CgL3root` and
`CgL3B`, but needed *before* `CgL3B` in the L3B argument, which breaks the circularity). -/
@[expose] def Cg13Three : Prop := ∀ g : Gmat, CgCand g → 3 ∣ orderOf g → ¬ 13 ∣ orderOf g

/-- `Cg13Three` follows from `CgL3root` and `CgL3B`. -/
theorem cg13Three_of (h3r : CgL3root) (h3B : CgL3B) : Cg13Three := by
  intro g hC h3 hd
  rcases cand_three h3r h3B hC h3 with h | h <;> omega

/-- **`CgLp 13 {13, 26, 104}`** from the word data, the `B`-level bound and `Cg13Three` -/
theorem cgLp13_of_data' [Finite NativeSporadic.B] (h0 : CgL0) (h3 : Cg13Three)
    (hB : ∀ s : NativeSporadic.B, orderOf s = 13 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 312)
    {Y A B E : Gmat} (hY : Y ^ 13 = 1) (hY1 : Y ≠ 1) (hA4 : A ^ 4 = tGmat) (hB2 : B * B = 1)
    (hBA : B * A = A ^ 3 * B) (hYA : Y * A = A * Y) (hYB : Y * B = B * Y)
    (hYE : Y * E = E * Y) (hE : E ^ 3 = 1) (hE1 : E ≠ 1) (hET : E * tGmat = tGmat * E) :
    CgLp 13 {13, 26, 104} := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hYo : orderOf Y = 13 := orderOf_eq_prime hY hY1
  have hEo : orderOf E = 3 := orderOf_eq_prime hE hE1
  have hYt : Y * tGmat = tGmat * Y := by
    rw [← hA4]; exact (Commute.pow_right (show Commute Y A from hYA) 4).eq
  have hcard : Nat.card (cent tGmat) = 2 * monsterBabyOrder := h0
  have hdvd : 13 ∣ Nat.card (cent tGmat) := by rw [hcard]; norm_num [monsterBabyOrder]
  have hnd : ¬ 13 ^ 2 ∣ Nat.card (cent tGmat) := by rw [hcard]; norm_num [monsterBabyOrder]
  have hC : Nat.card ↥(Subgroup.centralizer ({tGmat} : Set Gmat) ⊓
      Subgroup.centralizer ({Y} : Set Gmat) : Subgroup Gmat) ≤ 624 :=
    (card_cent_inf_le (by norm_num) (by norm_num) hB hYo hYt).trans (by norm_num)
  have hEY : E * Y = Y * E := hYE.symm
  have key := cover13 (t := tGmat) hYo hA4 tGmat_ne_one tGmat_sq hB2 hBA hYA hYB hEo hET hEY hC
  intro g hCand hd
  by_cases h3' : 3 ∣ orderOf g
  · exact absurd hd (h3 g hCand h3')
  obtain ⟨hg, -, -, hnc⟩ := hCand
  obtain ⟨d, hdC, hdm⟩ := exists_conj_into_cent (by norm_num) hdvd hnd hYo hYt hg hd
  have hdt : d * tGmat = tGmat * d := (Subgroup.mem_centralizer_singleton_iff.1 hdC)
  have ho : orderOf (d * g * d⁻¹) = orderOf g := orderOf_injective (MulAut.conj d).toMonoidHom
    (MulAut.conj d).injective g
  have h13 : 13 ∣ orderOf (d * g * d⁻¹) := by rw [ho]; exact hd
  have h3'' : ¬ 3 ∣ orderOf (d * g * d⁻¹) := by rw [ho]; exact h3'
  rcases key _ hdm h13 h3'' with h | h | h | ⟨w, hw⟩
  · simp [← ho, h]
  · simp [← ho, h]
  · simp [← ho, h]
  · exact absurd (isConj_of_witness hdt hw) hnc

/-- **`CgLp 13 {13, 26, 104}`** from the word data and the `B`-level bound -/
theorem cgLp13_of_data [Finite NativeSporadic.B] (h0 : CgL0) (h3r : CgL3root) (h3B : CgL3B)
    (hB : ∀ s : NativeSporadic.B, orderOf s = 13 →
      Nat.card ↥(Subgroup.centralizer ({s} : Set NativeSporadic.B)) ≤ 312)
    {Y A B E : Gmat} (hY : Y ^ 13 = 1) (hY1 : Y ≠ 1) (hA4 : A ^ 4 = tGmat) (hB2 : B * B = 1)
    (hBA : B * A = A ^ 3 * B) (hYA : Y * A = A * Y) (hYB : Y * B = B * Y)
    (hYE : Y * E = E * Y) (hE : E ^ 3 = 1) (hE1 : E ≠ 1) (hET : E * tGmat = tGmat * E) :
    CgLp 13 {13, 26, 104} :=
  cgLp13_of_data' h0 (cg13Three_of h3r h3B) hB hY hY1 hA4 hB2 hBA hYA hYB hYE hE hE1 hET

end CFSG.LeanEval.Ore.M
