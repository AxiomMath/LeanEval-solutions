module

public import LeanEval.Ore.Sporadic.M3B.P16.Final
public import LeanEval.Ore.Sporadic.M3B.P16.Hha3

/-!
# M3B P16: `h5` with `hHa` discharged

`p16_h5'` : `5 ∣ [C(tbw) : H0] - 1` from `bridge`/`h2A`/`hker` and the `R`-level data
`H1` (`hcls5`), `H2` (`3 ∣ |C_R(aR)|`), `H600` (`600 ≤ |C_R(aR)|`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated CFSG.Monster.B.Pinned CFSG.Open CFSG.Monster.Existence

theorem p16_h5' (hB : Bridge)
    (h2A : Nat.card ↥(Subgroup.centralizer ({uH0} : Set Gmat)) = 2 * monsterBabyOrder)
    (hker : rhoH0.ker = QQ.subgroupOf H0)
    (H1 : ∀ z ∈ rhoH0.range, orderOf z = 5 →
      (∃ h ∈ rhoH0.range, ∃ k : ℤ, ¬ (5 : ℤ) ∣ k ∧ h * z * h⁻¹ = aR hB ^ k) ∨
        16 ∣ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({z} : Set (GL (Fin 12) (ZMod 3)))))
    (H2 : 3 ∣ Nat.card ↥(rhoH0.range ⊓ Subgroup.centralizer ({aR hB} : Set (GL (Fin 12) (ZMod 3)))))
    (H600 : 600 ≤ Nat.card ↥(rhoH0.range ⊓
      Subgroup.centralizer ({aR hB} : Set (GL (Fin 12) (ZMod 3))))) :
    5 ∣ H0.relIndex (Subgroup.centralizer {tbw}) - 1 :=
  p16_h5 hB h2A hker (hHa_H0 hB h2A (not_five_dvd_ker hker) hker H2 H600) H1

end CFSG.LeanEval.Ore.M3B
