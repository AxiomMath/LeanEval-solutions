module

public import LeanEval.Ore.Lie.ReeF4.Gauss.Steps
public import LeanEval.Ore.Lie.ReeF4.Coord.Tri

/-!
# ²F₄: the orbit-0 radical `Rad₀ = {ucElt z | z₀ = 0}` and the additive coordinates `z₀, z₁`

Coordinates `0` and `1` have height `0`, so `mulCoord` is additive in them
(`mulCoord_ht0`); hence `z ↦ z₀`, `z ↦ z₁` are homomorphisms on `U`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
variable (hK : Nat.card K = 2 ^ (2 * m + 1))
include hK

theorem mulCoord_zero_zero : mulCoord m (0 : Fin 12 → K) 0 = 0 := by
  apply ucElt_injective hK
  rw [← ucElt_mul hK, ucElt_zero hK, mul_one]

theorem mulCoord_ht0 (k : Fin 12) (hk : ucHt k = 0) (x y : Fin 12 → K) :
    mulCoord m x y k = x k + y k := by
  obtain ⟨f, hf1, hf2⟩ := mulCoord_tri (K := K) m k
  have h1 : f x y = f 0 0 := hf1 x 0 y 0 (fun j hj => by omega)
  have h2 := hf2 0 0
  rw [mulCoord_zero_zero hK] at h2
  simp only [Pi.zero_apply, zero_add] at h2
  rw [hf2 x y, h1, ← h2]
  simp

theorem ucHt_zero_zero : ucHt (0 : Fin 12) = 0 := by decide
theorem ucHt_one_zero : ucHt (1 : Fin 12) = 0 := by decide

end CFSG.LeanEval.Ore
