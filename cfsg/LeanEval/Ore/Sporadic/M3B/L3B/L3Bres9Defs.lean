module

public import LeanEval.Ore.Sporadic.M3B.L3B.Assemble
public import LeanEval.Ore.Sporadic.M3B.L3B.X9Inst
public import LeanEval.Ore.Sporadic.M3B.L3B.LeafH9nonfree
public import LeanEval.Ore.Sporadic.M3B.MainIn
public import LeanEval.Ore.Sporadic.M3B.Leaf.Hlift
public import LeanEval.Ore.Sporadic.M3B.Leaf.HP13
public import LeanEval.Ore.Sporadic.M3B.Leaf.HHxGe
public import LeanEval.Ore.Sporadic.M3B.Leaf.HRat

/-!
# `L3Bres9` and `CoverDatum` (definitions; `BLUEPRINT-H9even.md` §5)
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster.Generated CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7 CFSG.Open
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.LeanEval.Ore.M3B
open scoped Matrix

/-- (subtask) order `9`: `g₃ ∈ H0` of order `9` with `tbw ∈ ⟨g₃⟩`, `g₂ ∈ H0` a commuting 2-element.
Then a 2B involution commutes with `g₃ g₂`. -/
def L3Bres9 : Prop := ∀ g₃ g₂ : Gmat, g₃ ∈ M3B.H0 → g₂ ∈ M3B.H0 → g₃ * g₂ = g₂ * g₃ →
  tbw ∈ Subgroup.zpowers g₃ → orderOf g₃ = 9 → (∃ b : ℕ, orderOf g₂ = 2 ^ b) →
  ∃ x : Gmat, IsConj xGmat x ∧ x * (g₃ * g₂) = (g₃ * g₂) * x

/-- The cover datum of `g ∈ H0`: an involution `T ≠ 1` of `ρ(H0)` with `mfix T ≠ 8`
(`T = -1`, or `rk (T-1) = 8`; lifts are `2B`) commuting with `ρ g`, and `v` with
`v (T+1) = 0`, `b (T-1) = v (ρ g - 1)` where `b = coord (z⁻¹ g⁻¹ z g)` is the `z`-cocycle. -/
def CoverDatum (g : H0) : Prop :=
  ∃ T : GL (Fin 12) (ZMod 3), T ∈ rhoH0.range ∧ T * T = 1 ∧ T ≠ 1 ∧ mfix T ≠ 8 ∧
    T * rhoH0 g = rhoH0 g * T ∧
    ∃ v : Fin 12 → ZMod 3, v ᵥ* ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) + 1) = 0 ∧
      CFSG.Monster.B.Pinned.coord 3 tbq tbw tbM (zH0⁻¹ * ((g : Gmat)⁻¹ * zH0 * g)) ᵥ*
        ((T : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1) =
      v ᵥ* ((rhoH0 g : Matrix (Fin 12) (Fin 12) (ZMod 3)) - 1)

end CFSG.LeanEval.Ore.M
