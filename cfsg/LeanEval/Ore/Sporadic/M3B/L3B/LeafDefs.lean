module

public import LeanEval.Ore.Sporadic.M3B.H0
public import LeanEval.Ore.Sporadic.M3B.Conj

/-!
# Light statements of the M-3B leaves `H9even`, `HJ13`

Kept apart from `L3B/X9Inst.lean` so that the leaf files (`LeafH9even`, `LeafHJ13`) only import
`H0 = C(tbw) ∩ tbL` and can be built independently of the M-3B base.
-/

@[expose] public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B

/-- every element of order 9 of `H0 = C(tbw)` with cube in `⟨tbw⟩` commutes with an involution
of `M` -/
def H9even : Prop := ∀ g ∈ H0, orderOf g = 9 → g ^ 3 ∈ Subgroup.zpowers tbw →
  ∃ x : Gmat, orderOf x = 2 ∧ x * g = g * x

/-- no such element of order 9 has centraliser in `H0` of order divisible by 13 -/
def HJ13 : Prop := ∀ u ∈ H0, orderOf u = 9 → u ^ 3 ∈ Subgroup.zpowers tbw →
  ¬ 13 ∣ Nat.card ↥(H0 ⊓ Subgroup.centralizer {u})

end CFSG.LeanEval.Ore.M
