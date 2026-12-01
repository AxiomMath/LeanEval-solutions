module

public import LeanEval.Ore.Sporadic.MLoc.NonReal.Chk

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF

/-- reversed concatenation: the word of the corpus product `A₁ * ⋯ * Aₙ` is `Aₙ ++ ⋯ ++ A₁` -/
@[expose] def catR : List (List Native.Gen) → List Native.Gen
  | [] => []
  | w :: t => catR t ++ w

/-- the product of the `gw`'s -/
@[expose] noncomputable def prodG (L : List (List Native.Gen)) : Gmat := (L.map gw).prod

@[simp] theorem prodG_nil : prodG [] = 1 := rfl

@[simp] theorem prodG_cons (w : List Native.Gen) (t : List (List Native.Gen)) :
    prodG (w :: t) = gw w * prodG t := by simp [prodG]

theorem gw_catR (A : List (List Native.Gen)) : gw (catR A) = prodG A := by
  induction A with
  | nil => simp [catR, gw_nil]
  | cons w t ih => rw [catR, gw_append, ih]; simp

theorem eqL {A B : List (List Native.Gen)} (h : wordLin (catR A) = wordLin (catR B)) :
    prodG A = prodG B := by
  rw [← gw_catR, ← gw_catR]; exact gw_eq_of_wl h

theorem neL {A : List (List Native.Gen)} (h : wordLin (catR A) ≠ wordLin []) : prodG A ≠ 1 := by
  rw [← gw_catR]; exact gw_ne_one_of_wl h

end CFSG.LeanEval.Ore.M.C5B.Gmat
