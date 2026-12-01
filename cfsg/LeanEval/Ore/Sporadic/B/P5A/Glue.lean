module

public import LeanEval.Ore.Sporadic.B.P5A.AutMapFinal
public import LeanEval.Ore.Sporadic.B.P5AOrd.Order
public import LeanEval.Ore.Sporadic.B.P5A.Card5A
public import LeanEval.Ore.Sporadic.B.P5ANc.Noncomm
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabBFive

/-!
# P5A B-side glue: `C_B(sFiveA) ↠ HS:2`

Applies `exists_C_to_hs100R_of_order14'` to `t = sFiveA`, `q0 = gTwoM ^ 5` and
`E = closure {hsAFive, hsBFive}`.
P5A-0 comes from `Card5A` and the non-commutation fact from `P5ANc.Noncomm`; no hypotheses remain.
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Dickson.I271 CFSG.RankThree.Native

/-- `E = ⟨hsAFive, hsBFive⟩ ≃ HS`. -/
@[expose] noncomputable def EFiveA : Subgroup NativeSporadic.B :=
  Subgroup.closure ({hsAFive, hsBFive} : Set NativeSporadic.B)

theorem EFiveA_le : EFiveA ≤ Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B) := by
  obtain ⟨-, -, -, has, hbs, -⟩ := bFiveHS_parts
  unfold EFiveA
  rw [Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | hx
  · exact Subgroup.mem_centralizer_singleton_iff.2 has
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Subgroup.mem_centralizer_singleton_iff.2 hbs

theorem EFiveA_equiv : Nonempty (↥EFiveA ≃* NativeSporadic.HS) := by
  obtain ⟨-, ha1, -, -, -, hrel⟩ := bFiveHS_parts
  exact nonempty_mulEquiv_HS_of_relators hsAFive hsBFive hrel ha1

theorem hsAFive_mem : hsAFive ∈ EFiveA := Subgroup.subset_closure (by simp)

/-- The glue theorem: `C_B(sFiveA)` surjects onto
`hs100R` with kernel `⟨sFiveA⟩`, compatibly with conjugation on `E`. -/
theorem P5A_surj_hs100R
    :
    ∃ (eE : ↥EFiveA ≃* NativeSporadic.HS)
      (Φ' : Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B) →* hs100R),
      Function.Surjective Φ' ∧ (∀ c, Φ' c = 1 ↔ (c : NativeSporadic.B) ∈ Subgroup.zpowers sFiveA) ∧
      ∀ (c : Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B)) (x y : EFiveA),
        (y : NativeSporadic.B) = c * x * (c : NativeSporadic.B)⁻¹ →
          (((eE.trans hs100Equiv) y : hs100P) : Equiv.Perm (Fin 100)) =
            (Φ' c : Equiv.Perm (Fin 100)) * (((eE.trans hs100Equiv) x : hs100P) :
              Equiv.Perm (Fin 100)) * (Φ' c : Equiv.Perm (Fin 100))⁻¹ := by
  haveI : Finite NativeSporadic.B :=
    Nat.finite_of_card_ne_zero (by rw [CFSG.RankThree.OddKernel.card_B_eq]; norm_num)
  obtain ⟨eE⟩ := EFiveA_equiv
  obtain ⟨Φ', h1, h2, h3⟩ := CFSG.LeanEval.Ore.exists_C_to_hs100R_of_order14' sFiveA
    (CFSG.HardMathSupport.Timmesfeld.SporadicBalance.gTwoM ^ 5) EFiveA eE
    orderOf_sFiveA EFiveA_le (by rw [card_centralizer_sFiveA]) CFSG.LeanEval.Ore.P5AOrd.orderOf_gTwoM_pow_five
    CFSG.LeanEval.Ore.P5AOrd.gTwoM_pow_five_mem_centralizer
    ⟨hsAFive, hsAFive_mem, CFSG.LeanEval.Ore.P5ANc.gTwoM_pow_seven_not_commute_hsAFive⟩
  exact ⟨eE, Φ', h1, h2, h3⟩

end CFSG.LeanEval.Ore.P5A
