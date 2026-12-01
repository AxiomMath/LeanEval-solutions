module

public import LeanEval.Ore.Lie.POmegaPlus.Piv.Form

/-!
# Eichler (Siegel) transformations `E(e,w)` in the plus model
-/

public section

namespace CFSG.LeanEval.Ore.Piv

open CFSG.Open Matrix

variable {m : ℕ} {K : Type} [Field K]

/-- `E(e,w)(x) = x + B(x,e) w - B(x,w) e - Q(w) B(x,e) e`. -/
@[expose] def eichFun_plus (e w x : Fin m ⊕ Fin m → K) : Fin m ⊕ Fin m → K :=
  x + Bp x e • w - Bp x w • e - (StatedQuadPlus m K w * Bp x e) • e

theorem eichFun_add_plus (e w x y : Fin m ⊕ Fin m → K) :
    eichFun_plus e w (x + y) = eichFun_plus e w x + eichFun_plus e w y := by
  unfold eichFun_plus
  simp only [Bp_add_left, add_smul, mul_add]
  module

theorem eichFun_smul_plus (e w : Fin m ⊕ Fin m → K) (c : K) (x : Fin m ⊕ Fin m → K) :
    eichFun_plus e w (c • x) = c • eichFun_plus e w x := by
  unfold eichFun_plus
  simp only [Bp_smul_left, mul_smul_comm, smul_sub, smul_add, smul_smul, mul_assoc]
  module

/-- `E(e,w)` as a linear map. -/
@[expose] def eichLin_plus (e w : Fin m ⊕ Fin m → K) : (Fin m ⊕ Fin m → K) →ₗ[K] (Fin m ⊕ Fin m → K) where
  toFun := eichFun_plus e w
  map_add' := eichFun_add_plus e w
  map_smul' := eichFun_smul_plus e w

theorem Q_eichFun_plus (e w x : Fin m ⊕ Fin m → K) (he : StatedQuadPlus m K e = 0) (hew : Bp e w = 0) :
    StatedQuadPlus m K (eichFun_plus e w x) = StatedQuadPlus m K x := by
  have hee : Bp e e = 0 := by rw [Bp_self, he]; ring
  have hwe : Bp w e = 0 := by rw [Bp_comm]; exact hew
  have e1 : eichFun_plus e w x = (x + Bp x e • w) + (-(Bp x w) - StatedQuadPlus m K w * Bp x e) • e := by
    unfold eichFun_plus; module
  rw [e1, quad_add_Bp, quad_add_Bp, quad_smul, quad_smul, he, Bp_add_left, Bp_smul_left,
    Bp_smul_right, Bp_smul_right, Bp_smul_right, hwe, Bp_comm x e]
  ring

theorem eichFun_neg_eichFun_plus (e w x : Fin m ⊕ Fin m → K) (he : StatedQuadPlus m K e = 0) (hew : Bp e w = 0) :
    eichFun_plus e (-w) (eichFun_plus e w x) = x := by
  have hee : Bp e e = 0 := by rw [Bp_self, he]; ring
  have hwe : Bp w e = 0 := by rw [Bp_comm]; exact hew
  have hQ : StatedQuadPlus m K (-w) = StatedQuadPlus m K w := quad_neg w
  unfold eichFun_plus
  have hs : Bp (x + Bp x e • w - Bp x w • e - (StatedQuadPlus m K w * Bp x e) • e) e = Bp x e := by
    simp only [Bp_sub_left, Bp_add_left, Bp_smul_left, hwe, hee]; ring
  have ht : Bp (x + Bp x e • w - Bp x w • e - (StatedQuadPlus m K w * Bp x e) • e) (-w) =
      -(Bp x w) - 2 * StatedQuadPlus m K w * Bp x e := by
    rw [Bp_neg_right]
    simp only [Bp_sub_left, Bp_add_left, Bp_smul_left, hew, Bp_self w, hwe, hee]
    ring
  rw [hs, ht, hQ]
  module

/-- The matrix of `E(e,w)`. -/
@[expose] noncomputable def eichMat_plus (e w : Fin m ⊕ Fin m → K) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
  LinearMap.toMatrix' (eichLin_plus e w)

theorem eichMat_mulVec_plus (e w x : Fin m ⊕ Fin m → K) : eichMat_plus e w *ᵥ x = eichFun_plus e w x := by
  rw [eichMat_plus, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

theorem eichMat_mul_neg_plus (e w : Fin m ⊕ Fin m → K) (he : StatedQuadPlus m K e = 0) (hew : Bp e w = 0) :
    eichMat_plus e w * eichMat_plus e (-w) = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have hew' : Bp e (-w) = 0 := by rw [Bp_neg_right, hew, neg_zero]
  have := eichFun_neg_eichFun_plus e (-w) x he hew'
  simp only [neg_neg] at this
  simp [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, eichMat_mulVec_plus, this]

/-- `E(e,w)` as an element of `GL`. -/
@[expose] noncomputable def eichGL_plus (e w : Fin m ⊕ Fin m → K) (he : StatedQuadPlus m K e = 0)
    (hew : Bp e w = 0) : GL (Fin m ⊕ Fin m) K :=
  ⟨eichMat_plus e w, eichMat_plus e (-w), eichMat_mul_neg_plus e w he hew, by
    have hew' : Bp e (-w) = 0 := by rw [Bp_neg_right, hew, neg_zero]
    have := eichMat_mul_neg_plus e (-w) he hew'
    simpa using this⟩

theorem eichGL_mulVec_plus (e w : Fin m ⊕ Fin m → K) (he : StatedQuadPlus m K e = 0) (hew : Bp e w = 0)
    (x : Fin m ⊕ Fin m → K) :
    (eichGL_plus e w he hew : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *ᵥ x = eichFun_plus e w x :=
  eichMat_mulVec_plus e w x

theorem eichGL_inv_mulVec_plus (e w : Fin m ⊕ Fin m → K) (he : StatedQuadPlus m K e = 0) (hew : Bp e w = 0)
    (x : Fin m ⊕ Fin m → K) :
    (((eichGL_plus e w he hew)⁻¹ : GL (Fin m ⊕ Fin m) K) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *ᵥ x =
      eichFun_plus e (-w) x :=
  eichMat_mulVec_plus e (-w) x

theorem eichGL_mem_plus (e w : Fin m ⊕ Fin m → K) (he : StatedQuadPlus m K e = 0) (hew : Bp e w = 0) :
    eichGL_plus e w he hew ∈ isoGrp (StatedQuadPlus m K) := by
  rw [mem_isoGrp_iff]
  intro x
  rw [eichGL_mulVec_plus]
  exact Q_eichFun_plus e w x he hew

end CFSG.LeanEval.Ore.Piv
