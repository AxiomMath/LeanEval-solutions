module

public import LeanEval.Ore.Sporadic.BP.CapP
public import CFSG.Monster.Existence.StdOdd.Cert.Cent17
public import CFSG.Monster.Existence.StdOdd.Cert.Cent19

/-!
# Caps on `C(u) ∩ C(x)` in the Baby Monster

For `u` in class 2A of `B` the centraliser `C(u)` is the extension `Eam` of `²E₆(2)` (via the standard
odd-order centraliser certificates); `capB_of_hT` bounds `|C(u) ∩ C(x)| ≤ 4 M` for `x` of odd prime order
`p` commuting with `u`, assuming centralisers of order-`p` elements of `²E₆(2)` have order `≤ M`
(proved with `BP/CapP`).  Instances `capB_17` (`≤ 68`) and `capB_19` (`≤ 76`) use the certified
centraliser orders of the Sylow elements of order 17, 19 in `²E₆(2)`.
-/

public section

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BP

open Subgroup CFSG.Blueprint.NativeSporadic CFSG.Monster.GMS CFSG.Monster.Existence
  CFSG.LieType.Chevalley.C2E6Std CFSG.EvenSporadicStandard.HypOne.BabyHyp.B68
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThirteen
  CFSG.Monster.B.TwoA.Amalgam

/-- Generic cap: for `u` in class 2A of `B` and `x` of prime order `p` commuting with `u`,
`|C(u) ∩ C(x)| ≤ 4 M` once the centralisers of order-`p` elements of `²E₆(2)` have order `≤ M`. -/
theorem capB_of_hT (p M : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hT : ∀ y : stdGroup, orderOf y = p → Nat.card (centralizer ({y} : Set stdGroup)) ≤ M)
    {u x : B} (hu : BabyInv 0 u) (hx : orderOf x = p) (hux : u * x = x * u) :
    Nat.card (centralizer ({u} : Set B) ⊓ centralizer ({x} : Set B) : Subgroup B) ≤ 4 * M := by
  have hfin : Finite B := CFSG.Monster.B.Pinned.finite_B
  have h3 : Nat.card ↥(centralizer ({babyRep 3} : Set B)) ≠ babyCentOrder 0 := by
    have h3' : Nat.card ↥(centralizer ({babyRep 3} : Set B)) = babyCentOrder 2 :=
      natCard_centralizer_rep_three
    rw [h3']
    decide
  obtain ⟨ψ⟩ := StdOdd.nonempty_centralizer_mulEquiv_Eam_of_babyInv_zero h3 hu
  have hxC : x ∈ centralizer ({u} : Set B) := (mem_centralizer_singleton_iff (G := B)).2 hux.symm
  let x' : ↥(centralizer ({u} : Set B)) := ⟨x, hxC⟩
  have hx' : orderOf x' = p := by
    rw [← hx]
    exact Subgroup.orderOf_mk _ _
  have hfinE : Finite ↥Eam := Finite.of_equiv _ ψ.toEquiv
  have hy : orderOf (ψ x') = p := by
    rw [MulEquiv.orderOf_eq]
    exact hx'
  obtain ⟨hidx, -, -, -, hZ2, ⟨e⟩, -⟩ := short_F4_derived_standard_perfect_cover
  have hE := card_centralizer_le_of_coverP p M hp2 hidx hZ2 e hT hy
  exact (card_inf_centralizer_le_of_mulEquiv (G := B) hxC ψ).trans hE


private theorem hT_of_rep (p M : ℕ) [Fact p.Prime] (hp2 : ¬ p ^ 2 ∣ Nat.card stdGroup) (r : stdGroup)
    (hr : orderOf r = p) (hc : Nat.card (centralizer ({r} : Set stdGroup)) = M) :
    ∀ y : stdGroup, orderOf y = p → Nat.card (centralizer ({y} : Set stdGroup)) ≤ M := by
  intro y hy
  have hfin : Finite stdGroup := StdOdd.Cert.rgrp_finite
  rw [StdOdd.Cert.card_centralizer_eq_of_sylow_prime hp2 hr hy, hc]

/-- `|C(u) ∩ C(x)| ≤ 68` for `u ∈ 2A`, `x` of order 17. -/
theorem capB_17 {u x : B} (hu : BabyInv 0 u) (hx : orderOf x = 17) (hux : u * x = x * u) :
    Nat.card (centralizer ({u} : Set B) ⊓ centralizer ({x} : Set B) : Subgroup B) ≤ 68 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hp2 : ¬ 17 ^ 2 ∣ Nat.card stdGroup := by rw [card_stdGroup]; norm_num
  exact (capB_of_hT 17 17 (by norm_num) (hT_of_rep 17 17 hp2 _ StdOdd.Cert.orderOf_rep17
    StdOdd.Cert.card_centralizer_rep17) hu hx hux).trans (by norm_num)

/-- `|C(u) ∩ C(x)| ≤ 76` for `u ∈ 2A`, `x` of order 19. -/
theorem capB_19 {u x : B} (hu : BabyInv 0 u) (hx : orderOf x = 19) (hux : u * x = x * u) :
    Nat.card (centralizer ({u} : Set B) ⊓ centralizer ({x} : Set B) : Subgroup B) ≤ 76 := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hp2 : ¬ 19 ^ 2 ∣ Nat.card stdGroup := by rw [card_stdGroup]; norm_num
  exact (capB_of_hT 19 19 (by norm_num) (hT_of_rep 19 19 hp2 _ StdOdd.Cert.orderOf_rep19
    StdOdd.Cert.card_centralizer_rep19) hu hx hux).trans (by norm_num)

end CFSG.LeanEval.Ore.BP
