module

public import CFSG.LieType.Chevalley.RankOneCentralImage
public import CFSG.LieType.Chevalley.SimpleRootSubgroups
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FieldSimp

/-!
# Rank-one identity `x(b) y(c) = y(c/ν) h(ν) x(b/ν)`, `ν = 1 + b c`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag} {K : Type} [Field K]

theorem sl2_xy (b c : K) (hν : 1 + b * c ≠ 0) :
    uSL b * vSL c = vSL (c / (1 + b * c)) * HSL (Units.mk0 (1 + b * c) hν) * uSL (b / (1 + b * c)) := by
  have hν' : 1 + c * b ≠ 0 := by rwa [mul_comm]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [uSL, vSL, HSL, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem xUnit_mul_yUnit (i : Fin τ.rank) (b c : K) (hν : 1 + b * c ≠ 0) :
    xUnit τ K i b * yUnit τ K i c =
      yUnit τ K i (c / (1 + b * c)) * torusElt τ K i (Units.mk0 (1 + b * c) hν) *
        xUnit τ K i (b / (1 + b * c)) := by
  obtain ⟨ρ, hu, hv, hH, -⟩ := exceptional_ordinary_rank_one_central_image τ K i
  have := congrArg ρ (sl2_xy b c hν)
  simpa [map_mul, hu, hv, hH] using this

end CFSG.LeanEval.Ore.Chev
