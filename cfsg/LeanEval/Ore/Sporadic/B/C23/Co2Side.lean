module

public import LeanEval.Ore.Sporadic.B.C23.CoFix

/-!
# B, 23: elements of order 23 of the native `Co2`

For `σ ∈ Co2` of order `23`: `σ - 1` has full rank `22`, and a `2`-element commuting with `σ` is trivial.
-/

public section

namespace CFSG.LeanEval.Ore.B23

open CFSG.LeanEval.Ore.Sporadic.Local.BA CFSG.Blueprint.NativeSporadic Matrix

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

local notation "Mt" => Matrix (Fin 22) (Fin 22) (ZMod 2)

theorem orderOf_eps {σ : Co2} (h : orderOf σ = 23) : orderOf (eps σ) = 23 := by
  rw [orderOf_injective eps eps_injective σ]; exact h

theorem rank_co2_order23 {σ : Co2} (h : orderOf σ = 23) :
    (σ.val.val - 1 : Mt).rank = 22 := by
  have hf := fix_of_order23 (eps σ) ⟨σ, rfl⟩ (orderOf_eps h)
  have hinj : Function.Injective (σ.val.val - 1 : Mt)ᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply hf v
    have h1 : (σ.val.val - 1 : Mt)ᵀ.mulVec v = 0 := hv
    rw [Matrix.mulVec_transpose] at h1
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero] at h1
    exact h1
  rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  simp

theorem co2_two_elt {σ : Co2} (h : orderOf σ = 23) {s : Co2} (hs : s * σ = σ * s) {m : ℕ}
    (hm : s ^ (2 ^ m) = 1) : s = 1 := by
  apply eps_injective
  rw [map_one]
  refine two_elt_trivial (eps σ) ⟨σ, rfl⟩ (orderOf_eps h) (eps s) ?_ m ?_
  · rw [← map_mul, ← map_mul, hs]
  · rw [← map_pow, hm, map_one]

end CFSG.LeanEval.Ore.B23
