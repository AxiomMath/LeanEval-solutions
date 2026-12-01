module

public import LeanEval.Ore.Lie.POmegaPlus.Two.Tens
public import LeanEval.Ore.Lie.POmegaPlus.Peel.LeviSpin

/-!
# `Ω⁺₄`: the transposition `τ = r_J` and `t_ν = r_I r_{D'}` as reflections
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix CFSG.ClassicalGroups.Orthogonal CFSG.LieType.Universal.Spin

variable {K : Type} [Field K]

/-- Transposition of `2×2` matrices as a linear map. -/
@[expose] def trLin : Matrix (Fin 2) (Fin 2) K →ₗ[K] Matrix (Fin 2) (Fin 2) K where
  toFun := Matrix.transpose
  map_add' := Matrix.transpose_add
  map_smul' := Matrix.transpose_smul

/-- The matrix of `v ↦ ofM (toM v)ᵀ`. -/
@[expose] noncomputable def tauMat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K :=
  LinearMap.toMatrix' (ofMLin ∘ₗ trLin ∘ₗ toMLin)

theorem tauMat_mulVec (v : Fin 2 ⊕ Fin 2 → K) : tauMat *ᵥ v = ofM (toM v)ᵀ := by
  rw [tauMat, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

theorem tauMat_mul_self : (tauMat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K) * tauMat = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  simp [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, tauMat_mulVec, toM_ofM, ofM_toM]

theorem quad_tauMat (v : Fin 2 ⊕ Fin 2 → K) :
    StatedQuadPlus 2 K (tauMat *ᵥ v) = StatedQuadPlus 2 K v := by
  rw [tauMat_mulVec, quad_eq_det, quad_eq_det, toM_ofM, Matrix.det_transpose]

/-- `τ` as an element of `GL`. -/
@[expose] noncomputable def tauGL : GL (Fin 2 ⊕ Fin 2) K :=
  ⟨tauMat, tauMat, tauMat_mul_self, tauMat_mul_self⟩

theorem tauGL_mem : (tauGL : GL (Fin 2 ⊕ Fin 2) K) ∈ isoGrp (StatedQuadPlus 2 K) := by
  rw [mem_isoGrp_iff]; exact quad_tauMat

theorem tauGL_acts : Acts ((tauGL : GL (Fin 2 ⊕ Fin 2) K) : Matrix _ _ K) 1 1 true := by
  intro v; simp [tauGL, tauMat_mulVec, trB]

theorem tauGL_mul_self : (tauGL : GL (Fin 2 ⊕ Fin 2) K) * tauGL = 1 :=
  Units.ext tauMat_mul_self


/-- Polar form of `det`. -/
@[expose] def bM (X Y : Matrix (Fin 2) (Fin 2) K) : K := (X + Y).det - X.det - Y.det

theorem Bp2_eq (v w : Fin 2 ⊕ Fin 2 → K) : Bp 2 v w = bM (toM v) (toM w) := by
  have h := Q_add_Bp 2 v w
  rw [quad_eq_det, quad_eq_det, quad_eq_det, toM_add] at h
  unfold bM
  linear_combination -h

theorem ofM_sub (X Y : Matrix (Fin 2) (Fin 2) K) : ofM (X - Y) = ofM X - ofM Y := by
  funext i
  rcases i with i | i <;> fin_cases i <;> simp [ofM] <;> ring

/-- The reflection in the vector `ofM U`, as a vector formula. -/
theorem refl_ofM (U : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 ⊕ Fin 2 → K) :
    v - (Bp 2 (ofM U) v / StatedQuadPlus 2 K (ofM U)) • ofM U =
      ofM (toM v - (bM U (toM v) / U.det) • U) := by
  rw [Bp2_eq, quad_eq_det, toM_ofM, ofM_sub, ofM_smul, ofM_toM]

variable [Finite K]

theorem reflection_ofM_apply (U : Matrix (Fin 2) (Fin 2) K) [Invertible (quadPlus 2 K (ofM U))]
    (v : Fin 2 ⊕ Fin 2 → K) :
    ((TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus 2 K) (ofM U) :
      TauCeti.QuadraticMap.orthogonalGroup (quadPlus 2 K)) : (Fin 2 ⊕ Fin 2 → K) ≃ₗ[K] (Fin 2 ⊕ Fin 2 → K)) v =
      ofM (toM v - (bM U (toM v) / U.det) • U) := by
  rw [TauCeti.QuadraticMap.coe_reflectionOrthogonal,
    TauCeti.QuadraticMap.reflection_apply_eq_sub_div, polar_quadPlus_eq_Bp, quadPlus_apply']
  exact refl_ofM U v


/-- `J = E₁₂ - E₂₁`. -/
@[expose] def Jm : Matrix (Fin 2) (Fin 2) K := !![0, 1; -1, 0]

theorem quad_ofM_det (U : Matrix (Fin 2) (Fin 2) K) : quadPlus 2 K (ofM U) = U.det := by
  rw [quadPlus_apply', quad_eq_det, toM_ofM]

theorem tau_eq_reflection (h1 : quadPlus 2 K (ofM (Jm : Matrix (Fin 2) (Fin 2) K)) ≠ 0)
    [Invertible (quadPlus 2 K (ofM (Jm : Matrix (Fin 2) (Fin 2) K)))] :
    ogEquivP 2 ⟨tauGL, tauGL_mem⟩ =
      TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus 2 K) (ofM (Jm : Matrix (Fin 2) (Fin 2) K)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [ogEquivP_coe, toLinEquiv_apply]
  show tauMat *ᵥ v = _
  rw [tauMat_mulVec, reflection_ofM_apply]
  congr 1
  ext i j
  have hJ : (Jm : Matrix (Fin 2) (Fin 2) K).det = 1 := by simp [Jm, Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp [bM, Jm, hJ, Matrix.det_fin_two, Matrix.transpose_apply] <;> ring


/-- `t_ν : X ↦ diag(1,ν) X diag(ν⁻¹,1)`. -/
@[expose] noncomputable def tNu (ν : K) (hν : ν ≠ 0) : GL (Fin 2 ⊕ Fin 2) K :=
  tensGL !![1, 0; 0, ν] !![ν⁻¹, 0; 0, 1] (by simp [Matrix.det_fin_two, hν])
    (by simp [Matrix.det_fin_two, hν])

theorem tNu_mem (ν : K) (hν : ν ≠ 0) : tNu ν hν ∈ isoGrp (StatedQuadPlus 2 K) :=
  tensGL_mem_iso _ _ _ _ (by simp [Matrix.det_fin_two, hν])

theorem tNu_acts (ν : K) (hν : ν ≠ 0) :
    Acts ((tNu ν hν : GL (Fin 2 ⊕ Fin 2) K) : Matrix _ _ K) !![1, 0; 0, ν] !![ν⁻¹, 0; 0, 1] false :=
  tensGL_acts _ _ _ _

theorem tNu_eq_reflections (ν : K) (hν : ν ≠ 0)
    [Invertible (quadPlus 2 K (ofM (1 : Matrix (Fin 2) (Fin 2) K)))]
    [Invertible (quadPlus 2 K (ofM (!![ν, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K)))] :
    ogEquivP 2 ⟨tNu ν hν, tNu_mem ν hν⟩ =
      TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus 2 K) (ofM (1 : Matrix (Fin 2) (Fin 2) K)) *
        TauCeti.QuadraticMap.reflectionOrthogonal (quadPlus 2 K)
          (ofM (!![ν, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K)) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [ogEquivP_coe, toLinEquiv_apply, Subgroup.coe_mul, LinearEquiv.mul_apply]
  show tensMat _ _ *ᵥ v = _
  rw [tensMat_mulVec, reflection_ofM_apply, reflection_ofM_apply, toM_ofM]
  have hD : (!![ν, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K).det = ν := by simp [Matrix.det_fin_two]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bM, hD, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
      first | ring1 | (field_simp [hν]; ring1) | (field_simp [hν])

end CFSG.LeanEval.Ore
