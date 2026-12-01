module

public import CFSG.LieType.Chevalley.RankOneGaussian
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# `sl2Field σ`: the entrywise field automorphism of `SL₂(K)`
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.LieType.Chevalley

variable {K : Type} [Field K]

/-- Entrywise action of a field automorphism on `SL₂(K)`. -/
@[expose] def sl2Field (σ : K ≃+* K) : MulAut (SL2 K) where
  toFun g := Matrix.SpecialLinearGroup.map σ.toRingHom g
  invFun g := Matrix.SpecialLinearGroup.map σ.symm.toRingHom g
  left_inv g := by
    ext i j
    simp
  right_inv g := by
    ext i j
    simp
  map_mul' g h := map_mul (Matrix.SpecialLinearGroup.map σ.toRingHom) g h

theorem sl2Field_apply (σ : K ≃+* K) (g : SL2 K) (i j : Fin 2) :
    ((sl2Field σ g : SL2 K) : Matrix (Fin 2) (Fin 2) K) i j =
      σ ((g : Matrix (Fin 2) (Fin 2) K) i j) :=
  rfl

end NikolovSegal.Quasisimple.LargeField.SR
