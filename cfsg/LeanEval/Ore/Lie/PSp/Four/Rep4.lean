module

public import LeanEval.Ore.Lie.PSp.Four.Rep
public import LeanEval.Ore.Lie.PSp.Four.GF4
public import Mathlib.Data.Matrix.Composition

/-!
# The representation of `PSp_4(𝔽₄)` on `𝔽₂^32`

`g ↦ g ⊗ g` on `𝔽₄^16` (`Rep.lean`), followed by restriction of scalars `𝔽₄ → M₂(𝔽₂)`
(`a + bω ↦ [[a, b], [b, a + b]]`).
-/

public section

namespace CFSG.LeanEval.Ore.PSp4

open Matrix CFSG.Open CFSG.ClassicalInvolution.Models.SymplecticPairs
open CFSG.LieType.Universal.Symplectic.SpExtras (mat)

namespace GF4

/-- Restriction of scalars: multiplication by `x` on the basis `1, ω`. -/
@[expose] def ι : GF4 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) where
  toFun x := !![x.a, x.b; x.b, x.a + x.b]
  map_one' := by decide +kernel
  map_mul' := by decide +kernel
  map_zero' := by decide +kernel
  map_add' := by decide +kernel

end GF4

/-- Restriction of scalars on `16 × 16` matrices. -/
@[expose] def realify : Matrix (Fin 16) (Fin 16) GF4 →* Matrix (Fin 32) (Fin 32) (ZMod 2) where
  toFun M := reindex (finProdFinEquiv : Fin 16 × Fin 2 ≃ Fin 32) finProdFinEquiv
    (Matrix.compRingEquiv (Fin 16) (Fin 2) (ZMod 2) (M.map GF4.ι))
  map_one' := by
    have h : (1 : Matrix (Fin 16) (Fin 16) GF4).map GF4.ι = 1 := by
      simpa using (GF4.ι.mapMatrix).map_one
    rw [h, map_one]
    simp
  map_mul' A B := by
    have h : (A * B).map GF4.ι = A.map GF4.ι * B.map GF4.ι := by
      simpa using (GF4.ι.mapMatrix).map_mul A B
    rw [h, map_mul]
    simp [Matrix.submatrix_mul_equiv]

/-- `g ↦ R (g ⊗ g)` on `Sp_4(𝔽₄)`. -/
@[expose] noncomputable def ρ4₀ : StatedSp 2 GF4 →* Matrix (Fin 32) (Fin 32) (ZMod 2) :=
  realify.comp (ρ₀ GF4)

/-- `g ↦ R (g ⊗ g)` on `PSp_4(𝔽₄)`. -/
@[expose] noncomputable def ρ4 : StatedProj (StatedSp 2 GF4) →* Matrix (Fin 32) (Fin 32) (ZMod 2) :=
  QuotientGroup.lift _ ρ4₀ (fun x hx => by
    show realify (ρ₀ GF4 x) = 1
    rw [ρ₀_scalar x hx, map_one])

theorem ρ4_mk (x : StatedSp 2 GF4) :
    ρ4 (QuotientGroup.mk x) = realify (kron16 (m4 (mat 2 GF4 x))) := rfl

end CFSG.LeanEval.Ore.PSp4
