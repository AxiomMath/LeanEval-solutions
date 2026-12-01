module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeRationalAffine
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScalingTransition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeCuspCoordinates
open Matrix Matrix.SpecialLinearGroup UpperHalfPlane FrickeRationalAffine
open CuspScaling CuspWidthArithmetic
open scoped MatrixGroups
variable {q : ℕ} [NeZero q]

/-- The same genuine Fricke matrix over Q, used only to locate its rational cusp images. -/
def rational (q : ℕ) [NeZero q] : GL (Fin 2) ℚ :=
  .mkOfDetNeZero !![0,-1;(q:ℚ),0] (by
    simpa [Matrix.det_fin_two_of] using (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q:ℚ)≠0))

lemma rational_pos (q : ℕ) [NeZero q] : 0<(rational q).val.det := by
  change 0<(!![0,-1;(q:ℚ),0]:Matrix (Fin 2) (Fin 2) ℚ).det
  simpa [Matrix.det_fin_two_of] using (show (0:ℚ)<q from by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))

lemma real_rational (q : ℕ) [NeZero q] : real (rational q)=FrickeMatrix.W q := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [real,rational,FrickeMatrix.W,GeneralLinearGroup.map_apply]

/-- Actual positive rational affine coordinates at every integral image cusp. -/
lemma rational_affine (g : GL (Fin 2) ℚ) (hg : 0<g.val.det) (σ : KloostermanCosets.SL2) :
    ∃ δ : KloostermanCosets.SL2, ∃ A B : ℕ, ∃ b : ℝ,
      0<A ∧ 0<B ∧ ∀ x y : ℝ, 0<y →
      real g • (scaling q σ • ofComplex (⟨x,y⟩:ℂ)) =
        scaling q δ • ofComplex (⟨(A:ℝ)/B*x+b,(A:ℝ)/B*y⟩:ℂ) := by
  obtain ⟨δ,M,hc,hM,hEq⟩ := exists_triangle g hg σ
  have he : real g*mapGL ℝ σ=mapGL ℝ δ*real M := by
    have h := congrArg (fun K : GL (Fin 2) ℚ => real K) hEq
    simpa only [real,map_mul,←real_SL] using h
  obtain ⟨hslope,hpoint⟩ := affine M hM hc
  let a : ℚ := (M 0 0/M 1 1)*(width q σ:ℚ)/(width q δ:ℚ)
  let b : ℝ := ((M 0 1/M 1 1:ℚ):ℝ)/(width q δ:ℝ)
  have hws : (0:ℚ)<width q σ := by exact_mod_cast width_pos q σ
  have hwd : (0:ℚ)<width q δ := by exact_mod_cast width_pos q δ
  have ha : 0<a := div_pos (mul_pos hslope hws) hwd
  obtain ⟨A,B,hA,hB,hAB⟩ := positive_nat_ratio a ha
  refine ⟨δ,A,B,b,hA,hB,fun x y hy => ?_⟩
  have hy' : 0<(A:ℝ)/B*y := mul_pos (div_pos (by exact_mod_cast hA) (by exact_mod_cast hB)) hy
  simp only [scaling,mul_smul]
  rw [←mul_smul (real g) (mapGL ℝ σ),he,mul_smul]
  apply congrArg (fun z : ℍ => mapGL ℝ δ • z)
  apply UpperHalfPlane.ext
  rw [hpoint,CuspScalingTransition.dilation_coe,CuspScalingTransition.dilation_coe,
    ofComplex_apply_of_im_pos hy,ofComplex_apply_of_im_pos hy']
  change ((M 0 0/M 1 1:ℚ):ℂ)*((width q σ:ℂ)*(⟨x,y⟩:ℂ))+
      ((M 0 1/M 1 1:ℚ):ℂ)=
    (width q δ:ℂ)*(⟨(A:ℝ)/B*x+b,(A:ℝ)/B*y⟩:ℂ)
  rw [←hAB]
  have hwdR : (width q δ:ℝ)≠0 := by exact_mod_cast (width_pos q δ).ne'
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,a,b] <;> field_simp

lemma exists_affine (σ : KloostermanCosets.SL2) :
    ∃ δ : KloostermanCosets.SL2, ∃ A B : ℕ, ∃ b : ℝ,
      0<A ∧ 0<B ∧ ∀ x y : ℝ, 0<y →
      FrickeMatrix.W q • (scaling q σ • ofComplex (⟨x,y⟩:ℂ)) =
        scaling q δ • ofComplex (⟨(A:ℝ)/B*x+b,(A:ℝ)/B*y⟩:ℂ) := by
  simpa only [real_rational] using rational_affine (q := q) (rational q) (rational_pos q) σ

end DirichletWeylBound.FrickeCuspCoordinates
