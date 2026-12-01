module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPrimitiveOrbits
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspCompactCore

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPrimitiveHeight
open Classical Complex Matrix Matrix.SpecialLinearGroup AllCuspLogPackets AllCuspCellCode
open BinaryPrimitiveSigns HyperbolicQuotient
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Genuine imaginary height divided by the chosen cusp's exact positive width. -/
def height (j : SingularCusp χ) (g : SL(2,ℤ)) (z : UpperHalfPlane) : ℝ :=
  (g • z).im/(width χ j:ℝ)

lemma height_translate (j : SingularCusp χ) (g : SL(2,ℤ)) (n : ℤ) (z : UpperHalfPlane) :
    height χ j (KloostermanCosets.translation n*g) z=height χ j g z := by
  unfold height
  rw [mul_smul,KloostermanCosets.translation_eq_T_zpow,UpperHalfPlane.modular_T_zpow_smul,UpperHalfPlane.vadd_im]

lemma height_neg (j : SingularCusp χ) (g : SL(2,ℤ)) (z : UpperHalfPlane) :
    height χ j (-g) z=height χ j g z := by
  unfold height
  rw [ModularGroup.SL_neg_smul]

lemma height_eq_of_class (j : SingularCusp χ) (g h : SL(2,ℤ))
    (he : classify (bottom g)=classify (bottom h)) (z : UpperHalfPlane) :
    height χ j g z=height χ j h z := by
  obtain ⟨n,rfl | rfl⟩ := (bottom_class_eq_iff g h).mp he
  · rw [height_translate]
  · rw [height_neg,height_translate]

lemma height_representative (j : SingularCusp χ) (g : SL(2,ℤ)) (z : UpperHalfPlane) :
    height χ j (BinaryPrimitiveMatrices.representative (BinaryPrimitiveSigns.representative (classify (bottom g)))) z=
      height χ j g z := by
  apply height_eq_of_class
  rw [bottom_representative]
  exact Quotient.out_eq _

lemma normalized_height (j : SingularCusp χ) (a : effectiveGamma0 q) (z : UpperHalfPlane) :
    ((CuspScaling.scaling q (RationalCuspAtlas.matrix j.val))⁻¹ • (a • z)).im=
      height χ j ((RationalCuspAtlas.matrix j.val)⁻¹*(CuspTransporterCount.lift a).val) z := by
  unfold height
  rw [CuspScaling.scaling,_root_.mul_inv_rev,mul_smul,←map_inv,CuspCompactCore.dilation_inverse_im]
  congr 1
  rw [←CuspTransporterCount.lift_smul a z,←map_inv,←mul_smul,←map_mul]
  rfl

lemma primitive_height_act (j : SingularCusp χ) (g : SL(2,ℤ)) (n : BinaryLatticeGCD.Primitive)
    (z : UpperHalfPlane) :
    height χ j (BinaryPrimitiveMatrices.representative (BinaryPrimitiveAction.act g n)) z=
      height χ j (BinaryPrimitiveMatrices.representative n) (g • z) := by
  exact congrArg (fun y : ℝ=>y/(width χ j:ℝ)) (BinaryPrimitiveAction.height_act g n z)

end DirichletWeylBound.AllCuspPrimitiveHeight
