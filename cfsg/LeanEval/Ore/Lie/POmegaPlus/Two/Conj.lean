module

public import LeanEval.Ore.Lie.POmegaPlus.Two.Comm

/-!
# The isometries `X ↦ pX` (`det p = 1`) and the bottom-right block of `X ↦ aXb`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

variable {K : Type} [Field K]

/-- `toM` as a linear map. -/
@[expose] def toMLin : (Fin 2 ⊕ Fin 2 → K) →ₗ[K] Matrix (Fin 2) (Fin 2) K where
  toFun := toM
  map_add' := toM_add
  map_smul' := toM_smul

/-- `ofM` as a linear map. -/
@[expose] def ofMLin : Matrix (Fin 2) (Fin 2) K →ₗ[K] (Fin 2 ⊕ Fin 2 → K) where
  toFun := ofM
  map_add' := ofM_add
  map_smul' := ofM_smul

/-- The matrix of `v ↦ ofM (p * toM v)`. -/
@[expose] noncomputable def leftMat (p : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K :=
  LinearMap.toMatrix' (ofMLin ∘ₗ (LinearMap.mulLeft K p) ∘ₗ toMLin)

theorem leftMat_mulVec (p : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 ⊕ Fin 2 → K) :
    leftMat p *ᵥ v = ofM (p * toM v) := by
  rw [leftMat, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

theorem leftMat_mul (p q : Matrix (Fin 2) (Fin 2) K) : leftMat p * leftMat q = leftMat (p * q) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, leftMat_mulVec, toM_ofM, Matrix.mul_assoc]

theorem leftMat_one : leftMat (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp [Matrix.toLin'_apply, leftMat_mulVec, ofM_toM]

/-- `v ↦ ofM (p * toM v)` as a `GL` element, for `det p = 1`. -/
@[expose] noncomputable def leftGL (p : Matrix (Fin 2) (Fin 2) K) (hp : p.det = 1) :
    GL (Fin 2 ⊕ Fin 2) K :=
  ⟨leftMat p, leftMat p⁻¹,
    by rw [leftMat_mul, Matrix.mul_nonsing_inv _ (by rw [hp]; exact isUnit_one), leftMat_one],
    by rw [leftMat_mul, Matrix.nonsing_inv_mul _ (by rw [hp]; exact isUnit_one), leftMat_one]⟩

theorem leftGL_acts (p : Matrix (Fin 2) (Fin 2) K) (hp : p.det = 1) :
    Acts ((leftGL p hp : GL (Fin 2 ⊕ Fin 2) K) : Matrix _ _ K) p 1 false := by
  intro v
  simp [leftGL, leftMat_mulVec, trB]

theorem leftGL_mem (p : Matrix (Fin 2) (Fin 2) K) (hp : p.det = 1) :
    leftGL p hp ∈ isoGrp (StatedQuadPlus 2 K) := by
  rw [mem_isoGrp_iff]
  intro v
  have := leftGL_acts p hp v
  rw [this, quad_eq_det, quad_eq_det, toM_ofM]
  simp [trB, Matrix.det_mul, hp]

/-- The bottom-right block of the matrix of `X ↦ aXb`. -/
theorem toBlocks₂₂_of_acts {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K}
    {a b : Matrix (Fin 2) (Fin 2) K} (h : Acts M a b false) :
    toBlocks₂₂ M = a 1 1 • b.adjugate := by
  ext i j
  have e : M (Sum.inr i) (Sum.inr j) = (M *ᵥ Pi.single (Sum.inr j) 1) (Sum.inr i) := by
    rw [Matrix.mulVec_single_one]; rfl
  rw [Matrix.toBlocks₂₂, Matrix.of_apply, e, h]
  fin_cases i <;> fin_cases j <;>
    simp [toM, ofM, trB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> ring

end CFSG.LeanEval.Ore
