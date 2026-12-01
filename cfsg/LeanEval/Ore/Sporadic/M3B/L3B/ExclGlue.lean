module

public import LeanEval.Ore.Sporadic.M3B.L3B.X9
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus

/-!
# Glue to 90bee5c7's `MLoc/ExclSplit.lean` (@39292a32): `X3root` and `X9`

The definitions `SevenBPow`, `Cand`, `X3root`, `X9` are restated verbatim from ExclSplit, in the
namespace `CFSG.LeanEval.Ore.M.ExclGlue` (to avoid clashing with ExclSplit when both are built).  Each is
definitionally equal to its ExclSplit counterpart, so on the integrated branch
`example : ExclGlue.X9 = X9 := rfl` and `x9_excl` is used directly.

* `x3root_excl (h3B) : X3root` — from `x3root_of`.
* `x9_excl (…) : X9` — from `x9'_of`, with `7 ∤ o` reproduced from ExclSplit's `X7` proof (it
  uses no `3 ∤ o`) and `11 ∤ o` from `h11core` (= `FiveBPrime.goodRoot_of_eleven_dvd`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.ExclGlue

open CFSG.Monster.Generated (Gmat)
open CFSG.AGLEmbedding.Norton.MON5_7 (tbw dG zG)
open CFSG.LeanEval.Ore.M3B CFSG.Monster.Existence CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

/-- the element has a power conjugate to the 7B representative `zG` -/
def SevenBPow (g : Gmat) : Prop :=
  7 ∣ orderOf g ∧ IsConj (g ^ (orderOf g / 7)) zG

/-- the residual candidates of `H_Excl′` -/
def Cand (g : Gmat) : Prop :=
  NoInvol g ∧ ¬ SevenBPow g ∧ ¬ GoodRoot g ∧ orderOf g ≠ 27 ∧ orderOf g ≠ 29 ∧
    orderOf g ≠ 41 ∧ orderOf g ≠ 59 ∧ orderOf g ≠ 71

/-- every element of order 3 is in 3A, 3C or 3B -/
def X3root : Prop := ∀ y : Gmat, orderOf y = 3 → IsConj t3A y ∨ IsConj t3C y ∨ IsConj tbw y

/-- no candidate has order divisible by 9 (given `o ≠ 27` in `Cand`) -/
def X9 : Prop := ∀ g : Gmat, Cand g → ¬ 9 ∣ orderOf g

/-- `X3root` from the 3B-uniqueness statement: order-3 elements not inverted by a 2A involution are
conjugate to `tbw`. -/
theorem x3root_excl (h3B : ∀ y : Gmat, orderOf y = 3 →
    ¬ CFSG.HardMathSupport.Timmesfeld.SporadicBalance.InvertedByTwoA y → IsConj tbw y) : X3root :=
  x3root_of h3B

/-- `7 ∤ o` for a candidate (the proof of ExclSplit's `X7`, which does not use `3 ∤ o`) -/
theorem seven_not_dvd {g : Gmat} (hg : Cand g) : ¬ 7 ∣ orderOf g := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  intro h7
  have ho := orderOf_pow_orderOf_div (orderOf_pos g).ne' h7
  have hm : g ^ (orderOf g / 7) ∈ Subgroup.zpowers g := Subgroup.npow_mem_zpowers _ _
  have h1 : g ^ (orderOf g / 7) ≠ 1 := fun h1 => by
    rw [h1, orderOf_one] at ho
    norm_num at ho
  rcases CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterSevenCensus.monsterSevenClasses
      _ ho with h | h
  · exact hg.2.2.1 ⟨_, hm, h1, Or.inr (Or.inr (Or.inr (Or.inl h.symm)))⟩
  · exact hg.2.1 ⟨h7, h⟩

/-- **X9** from `x9'_of`; `h11core` is `FiveBPrime.goodRoot_of_eleven_dvd`. -/
theorem x9_excl (hX3 : X3rootP) (hC : Subgroup.centralizer ({tbw} : Set Gmat) = H0)
    (hker : rhoH0.ker = QQ.subgroupOf H0)
    (hcard : Nat.card rhoH0.range = 2 * 448345497600)
    (h2B : ∀ x : H0, orderOf x = 2 → mfix (rhoH0 x) ≠ 8 → IsConj xGmat (x : Gmat))
    (zH0 : H0) (hz2 : orderOf zH0 = 2) (hzρ : rhoH0 zH0 = -1)
    (aH0 : H0) (haA : IsConj t5A (aH0 : Gmat)) (haH : orderOf aH0 = 5)
    (hcls5 : ∀ A ∈ rhoH0.range, orderOf A = 5 → mfix A = 0 ∨
      (mfix A = 4 ∧ ∃ h ∈ rhoH0.range, A = h * rhoH0 aH0 * h⁻¹))
    (h9even : ∀ g ∈ H0, orderOf g = 9 → g ^ 3 ∈ Subgroup.zpowers tbw →
      ∃ x : Gmat, orderOf x = 2 ∧ x * g = g * x)
    (hJ13 : ∀ u ∈ H0, orderOf u = 9 → u ^ 3 ∈ Subgroup.zpowers tbw →
      ¬ 13 ∣ Nat.card ↥(H0 ⊓ Subgroup.centralizer {u}))
    (h11core : ∀ g : Gmat, 11 ∣ orderOf g → GoodRoot g) : X9 :=
  fun g hg h9 => x9'_of hX3 hC hker hcard h2B zH0 hz2 hzρ aH0 haA haH hcls5 h9even hJ13 g hg.1
    hg.2.2.1 (seven_not_dvd hg) (fun h11 => hg.2.2.1 (h11core g h11)) hg.2.2.2.1 h9

end CFSG.LeanEval.Ore.M.ExclGlue
