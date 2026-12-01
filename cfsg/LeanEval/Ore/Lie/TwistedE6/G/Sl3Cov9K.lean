module

public import LeanEval.Ore.Lie.TwistedE6.G.Sl3Cov9F
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeSrc

/-!
# `SL₃(k)`, `|k| = 9`, `θ = (·)³`: the class-product cover of every `A ≠ 1`

`alphaSL θ g = W (θ g)⁻ᵀ W`, `W = [[0,0,1],[0,-1,0],[1,0,0]]` (the automorphism induced by `ω`).  For
`c ∈ {srcC3A α, srcC3B α}` every `A ≠ 1` is `P c P⁻¹ · Q (alphaSL θ c⁻¹) Q⁻¹`, given the kernel-checked
chunk facts for the two sources.
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open M3 Matrix
open scoped MatrixGroups

section Alpha

variable {k : Type*} [Field k]

/-- `W ∈ SL₃` -/
@[expose] def Wsl : SL(3, k) := ⟨!![0, 0, 1; 0, -1, 0; 1, 0, 0], by simp [Matrix.det_fin_three]⟩

/-- transpose as a map on `SL₃` -/
@[expose] def trSL (g : SL(3, k)) : SL(3, k) :=
  ⟨(g : Matrix (Fin 3) (Fin 3) k)ᵀ, by rw [Matrix.det_transpose]; exact g.2⟩

theorem trSL_val (g : SL(3, k)) : (trSL g : Matrix (Fin 3) (Fin 3) k) = (g : Matrix (Fin 3) (Fin 3) k)ᵀ :=
  rfl

/-- the automorphism of `SL₃(k)` induced by `ω`: `g ↦ W (θ g)⁻ᵀ W` -/
@[expose] def alphaSL (θ : k →+* k) (g : SL(3, k)) : SL(3, k) :=
  Wsl * trSL ((Matrix.SpecialLinearGroup.map θ g)⁻¹) * Wsl

theorem alphaSL_inv_val (θ : k →+* k) (c : SL(3, k)) :
    ((alphaSL θ c⁻¹ : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) =
      !![0, 0, 1; 0, -1, 0; 1, 0, 0] *
        (θ.mapMatrix (c : Matrix (Fin 3) (Fin 3) k))ᵀ * !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by
  unfold alphaSL
  rw [map_inv, inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, trSL_val,
    Matrix.SpecialLinearGroup.map_apply_coe]
  rfl

end Alpha


section Transfer

variable {k : Type} [Field k] (f : GF9 ≃+* k)

theorem det3_cA : det3 cA = 1 := by decide +kernel
theorem det3_cB : det3 cB = 1 := by decide +kernel
theorem det3_eA : det3 (eOf cA) = 1 := by decide +kernel
theorem det3_eB : det3 (eOf cB) = 1 := by decide +kernel

theorem slF_cA : slF f.toRingHom cA det3_cA = srcC3A (f (GF9.ofN 3)) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slF_val, toMat, M3.map, cA, compM, srcC3A, srcComp]

theorem slF_cB : slF f.toRingHom cB det3_cB = srcC3B (f (GF9.ofN 3)) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slF_val, toMat, M3.map, cB, compM, srcC3B, srcComp]

theorem wt_prod {k : Type} [Field k] (m : k) :
    (!![0, 0, 1; 0, -1, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) k) *
        (!![0, 0, 1; 1, 0, -m; 0, 1, 0])ᵀ * !![0, 0, 1; 0, -1, 0; 1, 0, 0] =
      !![0, m, 1; -1, 0, 0; 0, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.vecMul, dotProduct]

theorem mapMatrix_comp (θ : k →+* k) (m : k) :
    θ.mapMatrix (srcComp 0 m : Matrix (Fin 3) (Fin 3) k) = !![0, 0, 1; 1, 0, -θ m; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [srcComp, RingHom.mapMatrix_apply]

theorem slF_eA (θ : k →+* k) (hFr : ∀ c, θ c = c ^ 3) :
    slF f.toRingHom (eOf cA) det3_eA = alphaSL θ (srcC3A (f (GF9.ofN 3)))⁻¹ := by
  apply Subtype.ext
  rw [alphaSL_inv_val, srcC3A, mapMatrix_comp, wt_prod]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slF_val, toMat, M3.map, eOf, cA, compM, cubeT, Wg, mul3, GF9.cube, hFr] <;> ring

theorem slF_eB (θ : k →+* k) (hFr : ∀ c, θ c = c ^ 3) :
    slF f.toRingHom (eOf cB) det3_eB = alphaSL θ (srcC3B (f (GF9.ofN 3)))⁻¹ := by
  apply Subtype.ext
  rw [alphaSL_inv_val, srcC3B, mapMatrix_comp, wt_prod]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slF_val, toMat, M3.map, eOf, cB, compM, cubeT, Wg, mul3, GF9.cube, hFr] <;> ring

end Transfer

end CFSG.LeanEval.Ore.TwistedE6Core
