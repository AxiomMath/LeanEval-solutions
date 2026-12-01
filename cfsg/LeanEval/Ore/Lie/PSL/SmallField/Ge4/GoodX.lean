module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.GoodXAbs
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs

/-!
`exists_good_x` (R1): a vector `x` with `x, Tx, T²x` independent, `ρ x ≠ 0` and `κ ∉ K·Tx`,
for `T = A - 1`, `|K| ≥ 4`, provided some vector has `x, Tx, T²x` independent.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

theorem exists_good_x (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) {N : ℕ} (hN : 3 ≤ N)
    (A : Matrix (Fin N) (Fin N) K) (hA : GoodMat A)
    (hG : ∃ x : Fin N → K, LinearIndependent K ![x, (A - 1) *ᵥ x, (A - 1) *ᵥ ((A - 1) *ᵥ x)])
    (ρ κ : Fin N → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) :
    ∃ x : Fin N → K, LinearIndependent K ![x, (A - 1) *ᵥ x, (A - 1) *ᵥ ((A - 1) *ᵥ x)] ∧
      ρ ⬝ᵥ x ≠ 0 ∧ ∀ a : K, κ ≠ a • ((A - 1) *ᵥ x) := by
  let T : Module.End K (Fin N → K) := Matrix.mulVecLin (A - 1)
  let ρ' : (Fin N → K) →ₗ[K] K :=
    { toFun := fun x => ρ ⬝ᵥ x
      map_add' := fun x y => dotProduct_add ρ x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  have hρ' : ρ' ≠ 0 := by
    intro h
    apply hρ
    funext i
    have := LinearMap.congr_fun h (Pi.single i 1)
    simpa [ρ'] using this
  exact exists_good_x_abstract h4 T hG ρ' hρ' κ hκ

end CFSG.LeanEval.Ore
