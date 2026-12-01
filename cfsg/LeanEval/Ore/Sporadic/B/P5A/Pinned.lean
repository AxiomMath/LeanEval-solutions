module

public import LeanEval.Ore.Sporadic.B.P5A.Glue
public import LeanEval.Ore.Sporadic.B.P5A.Pres
public import LeanEval.Ore.Sporadic.B.P5A.Words

/-!
# `Φ′` pinned to concrete generators (piece A′)

Given a relator-satisfying pair `(a0, b0)` in `hs100P`, an outer `u1 ∈ hs100R`, and words `w1, w2`
(in `A, B`) with `q0·hsAFive·q0⁻¹ = w1(hsAFive, hsBFive)` etc. in `B` and the same relations for
`u1, a0, b0` in `hs100R`, the surjection `Φ′ : C_B(sFiveA) → hs100R` sends `hsAFive ↦ a0`,
`hsBFive ↦ b0`, `q0 ↦ u1`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.HardMathSupport.Dickson.I271 CFSG.RankThree.Native
open TauCeti.Sporadic (hsPresentation)

/-- `q0 = gTwoM ^ 5`. -/
@[expose] noncomputable def q0B : NativeSporadic.B := gTwoM ^ 5

theorem hsAFive_mem_C : hsAFive ∈ Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B) :=
  EFiveA_le hsAFive_mem

theorem hsBFive_mem : hsBFive ∈ EFiveA := Subgroup.subset_closure (by simp)

theorem hsBFive_mem_C : hsBFive ∈ Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B) :=
  EFiveA_le hsBFive_mem

theorem q0B_mem_C : q0B ∈ Subgroup.centralizer ({sFiveA} : Set NativeSporadic.B) :=
  CFSG.LeanEval.Ore.P5AOrd.gTwoM_pow_five_mem_centralizer

end CFSG.LeanEval.Ore.P5A
