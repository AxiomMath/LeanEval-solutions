module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeCuspCoordinates

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CrossLevelCuspCoordinates
open Matrix Matrix.SpecialLinearGroup UpperHalfPlane FrickeRationalAffine
open CuspScaling CuspWidthArithmetic
open scoped MatrixGroups
variable {q N : ℕ} [NeZero q] [NeZero N]

/-- Actual positive rational affine coordinates at every integral image cusp. -/
lemma rational_affine (g : GL (Fin 2) ℚ) (hg : 0<g.val.det) (σ : KloostermanCosets.SL2) :
    ∃ δ : KloostermanCosets.SL2, ∃ A B : ℕ, ∃ b : ℝ,
      0<A ∧ 0<B ∧ ∀ x y : ℝ, 0<y →
      real g • (scaling N σ • ofComplex (⟨x,y⟩:ℂ)) =
        scaling q δ • ofComplex (⟨(A:ℝ)/B*x+b,(A:ℝ)/B*y⟩:ℂ) := by
  obtain ⟨δ,M,hc,hM,hEq⟩ := exists_triangle g hg σ
  have he : real g*mapGL ℝ σ=mapGL ℝ δ*real M := by
    have h := congrArg (fun K : GL (Fin 2) ℚ => real K) hEq
    simpa only [real,map_mul,←real_SL] using h
  obtain ⟨hslope,hpoint⟩ := affine M hM hc
  let a : ℚ := (M 0 0/M 1 1)*(width N σ:ℚ)/(width q δ:ℚ)
  let b : ℝ := ((M 0 1/M 1 1:ℚ):ℝ)/(width q δ:ℝ)
  have hws : (0:ℚ)<width N σ := by exact_mod_cast width_pos N σ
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
  change ((M 0 0/M 1 1:ℚ):ℂ)*((width N σ:ℂ)*(⟨x,y⟩:ℂ))+
      ((M 0 1/M 1 1:ℚ):ℂ)=
    (width q δ:ℂ)*(⟨(A:ℝ)/B*x+b,(A:ℝ)/B*y⟩:ℂ)
  rw [←hAB]
  have hwdR : (width q δ:ℝ)≠0 := by exact_mod_cast (width_pos q δ).ne'
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,a,b] <;> field_simp

end DirichletWeylBound.CrossLevelCuspCoordinates
