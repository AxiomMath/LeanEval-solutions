module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionGamma0
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTailEnergy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionCuspCoordinates
open UpperHalfPlane ReflectionMatrix ReflectionGamma0 CuspScaling CuspStabilizer
open CuspWidthArithmetic CuspNebentypus KloostermanCosets Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
@[simp] lemma width_sl (σ : SL2) : width q (sl σ)=width q σ := by
  simp [width,sl]

lemma generator_gamma (σ : SL2) : gamma (generator q (sl σ))=(generator q σ)⁻¹ := by
  apply Subtype.ext
  apply Subtype.ext
  change (sl (conjugateTranslation (sl σ) (width q (sl σ)))).val =
    ((conjugateTranslation σ (width q σ))⁻¹).val
  rw [width_sl,sl_apply,SL2_inv_expl]
  change !![(conjugateTranslation (sl σ) (width q σ)) 0 0,
      -(conjugateTranslation (sl σ) (width q σ)) 0 1;
      -(conjugateTranslation (sl σ) (width q σ)) 1 0,
      (conjugateTranslation (sl σ) (width q σ)) 1 1] =
    !![(conjugateTranslation σ (width q σ)) 1 1,
      -(conjugateTranslation σ (width q σ)) 0 1;
      -(conjugateTranslation σ (width q σ)) 1 0,
      (conjugateTranslation σ (width q σ)) 0 0]
  rw [conjugate_matrix,conjugate_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl]
  ring

lemma singular_sl (χ : DirichletCharacter ℂ q) (σ : SL2) (hs : Singular χ σ) : Singular χ (sl σ) := by
  apply (singular_iff χ (sl σ)).mpr
  change nebentypus χ (generator q (sl σ))=1
  rw [← nebentypus_gamma χ, generator_gamma, map_inv]
  change (multiplier χ σ)⁻¹=1
  rw [(singular_iff χ σ).mp hs,inv_one]

lemma dilation_sl (σ : SL2) : dilation q (sl σ)=dilation q σ := by
  apply Subtype.ext
  change !![_,0;0,_]=!![_,0;0,_]
  simp only [width_sl]

lemma J_dilation (σ : SL2) : J*mapGL ℝ (dilation q σ)=mapGL ℝ (dilation q σ)*J := by
  apply Units.ext
  change !![-1,0;0,1] * (dilation q σ).val = (dilation q σ).val * !![-1,0;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilation,Matrix.mul_apply,Fin.sum_univ_two]

lemma scaling_sl (σ : SL2) : scaling q (sl σ)=J*scaling q σ*J := by
  unfold scaling
  change (sl σ : GL (Fin 2) ℝ) * mapGL ℝ (dilation q (sl σ)) = _
  rw [coe_sl,dilation_sl]
  simp only [mul_assoc]
  rw [J_dilation]
  rfl

lemma scaling_smul (σ : SL2) (z : UpperHalfPlane) :
    J • (scaling q σ • z)=scaling q (sl σ) • (J • z) := by
  rw [scaling_sl,mul_smul,mul_smul,J_involutive]

lemma J_ofComplex (x y : ℝ) (hy : 0<y) :
    J • UpperHalfPlane.ofComplex ⟨x,y⟩=UpperHalfPlane.ofComplex ⟨-x,y⟩ := by
  apply UpperHalfPlane.ext
  rw [coe_J_smul]
  simp only [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y⟩:ℂ)) hy,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨-x,y⟩:ℂ)) hy]
  apply Complex.ext <;> simp

lemma slice (F : UpperHalfPlane → ℂ) (σ : SL2) {y : ℝ} (hy : 0<y) (x : ℝ) :
    CuspTailEnergy.slice (q := q) (fun z => F (J • z)) σ y x=
      CuspTailEnergy.slice (q := q) F (sl σ) y (-x) := by
  unfold CuspTailEnergy.slice
  dsimp only
  rw [scaling_smul (q := q),J_ofComplex x y hy]

end DirichletWeylBound.ReflectionCuspCoordinates
