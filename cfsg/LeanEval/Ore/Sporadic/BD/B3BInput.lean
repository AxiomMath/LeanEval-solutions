module

public import LeanEval.Ore.Sporadic.BD.B3BFinal2
public import LeanEval.Ore.Sporadic.BD.B3BBuild
public import LeanEval.Ore.Sporadic.BD.B3BP.Conj
public import LeanEval.Ore.Sporadic.BD.B3BP.HC
public import LeanEval.Ore.Sporadic.BD.B3BP.E1
public import LeanEval.Ore.Sporadic.BD.B3BP.Cube
public import LeanEval.Ore.Sporadic.BD.B3BP.S9
public import LeanEval.Ore.Sporadic.BD.B3BP.W3
public import LeanEval.Ore.Sporadic.BD.B3BP.W9
public import LeanEval.Ore.Sporadic.Local.BA.ZB

/-!
# B-D named input `H_B3B` (0f508134's transport from M-3B)

848b0be3's `hodd3B_final` (`BD/B3BFinal.lean`) from the H4 data `H5Data B`, the 3′-layer, and the
identification of its 2B involution with `KB`'s centre.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.BD.B3B

open scoped commutatorElement
open CFSG.LeanEval.Ore.B3B CFSG.Monster CFSG.Monster.B CFSG.Monster.Tri CFSG.Monster.Generated CFSG.Monster.Existence
  CFSG.Monster.GMS CFSG.Blueprint CFSG.LeanEval.Ore.BM CFSG.Blueprint.NativeSporadic

/-- **H_B3B, part 1**: the H4 data for the 3B side from the pieces in `BD/B3BP/` -/
theorem H5_exists : ∃ H : CFSG.LeanEval.Ore.B3B.H5Data B, H.E.zB = CFSG.LeanEval.Ore.Sporadic.Local.BA.zB :=
  H5_exists_of D0 hC_D0 E1_D0 Cube_D0 S9_D0 W3_D0 W9_D0

/-- the 3B centraliser order, from the H4 data -/
theorem B3B_hcard : ∃ tB : B, orderOf tB = 3 ∧ Nat.card (Subgroup.centralizer ({tB} : Set B)) = 65303470080 := by
  obtain ⟨H, -⟩ := H5_exists
  exact ⟨H.D.t, H.D.orderOf_t, card_cent_final H⟩

/-- Covering statement for order-3 elements `t` not inverted by an element of the 2A-class
(`¬ InvA' t`): every `g` centralizing `t` with `t ∈ ⟨g⟩`, whose order is not a power of 3 and
whose involution part (when the order is even) is not conjugate to `zB`, is a commutator of `B`. -/
theorem hodd3B_final' : ∀ t : B, orderOf t = 3 → ¬ InvA' t →
    ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g →
      (¬ ∃ k, orderOf g = 3 ^ k) →
      (orderOf g % 2 = 0 → ¬ IsConj (g ^ (orderOf g / 2)) CFSG.LeanEval.Ore.Sporadic.Local.BA.zB) →
        g ∈ commutatorSet B := by
  obtain ⟨H, hH⟩ := H5_exists
  exact hodd3B_final_H5 H _ (by rw [hH])

end CFSG.LeanEval.Ore.BD.B3B
