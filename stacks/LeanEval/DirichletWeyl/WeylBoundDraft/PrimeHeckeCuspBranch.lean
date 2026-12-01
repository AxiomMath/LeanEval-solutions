module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspScalingTransition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeCuspBranch
open Matrix Matrix.SpecialLinearGroup PrimeHeckeRepresentatives PrimeHeckeReduction
open CuspScaling CuspWidthArithmetic CuspStabilizer Complex
open scoped MatrixGroups
variable (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q]

/-- The existing integral determinant-p reduction acts at every integral cusp. -/
theorem real_factorization (σ : PrimeHeckeRepresentatives.SL2) (i : Index p) :
    PrimeHeckeAction.real p i * mapGL ℝ σ =
      mapGL ℝ (gamma p σ i) * PrimeHeckeAction.real p (reindex p σ i) := by
  apply GeneralLinearGroup.ext
  intro j k
  have h := congrArg (fun M : Mat2 => (M j k : ℝ)) (gamma_factorization p σ i)
  have hm (a : PrimeHeckeRepresentatives.SL2) (j k : Fin 2) : (mapGL ℝ a) j k=(a j k : ℝ) := rfl
  simpa only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,PrimeHeckeAction.real_entry,hm,
    Int.cast_add,Int.cast_mul] using h.symm

/-- A standard triangular branch between true width dilations has positive rational scale. -/
theorem triangular_affine (σ δ : PrimeHeckeRepresentatives.SL2) (j : Index p) :
    ∃ A B : ℕ, ∃ b : ℝ, 0 < A ∧ 0 < B ∧ ∀ (x y : ℝ), 0 < y →
      PrimeHeckeAction.real p j • (mapGL ℝ (dilation q σ) • UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ)) =
      mapGL ℝ (dilation q δ) • UpperHalfPlane.ofComplex (⟨(A:ℝ)/B*x+b,(A:ℝ)/B*y⟩:ℂ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hs : 0 < (width q σ : ℝ) := by exact_mod_cast width_pos q σ
  have hd : 0 < (width q δ : ℝ) := by exact_mod_cast width_pos q δ
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  induction j using OnePoint.rec with
  | infty =>
    refine ⟨p*width q σ,width q δ,0,Nat.mul_pos hp (width_pos q σ),width_pos q δ,?_⟩
    intro x y hy
    have hy' : 0 < (((p*width q σ:ℕ):ℝ)/(width q δ)*y) := by
      push_cast
      positivity
    apply UpperHalfPlane.ext
    rw [PrimeHeckeAction.infinite_point,CuspScalingTransition.dilation_coe,
      CuspScalingTransition.dilation_coe,
      UpperHalfPlane.ofComplex_apply_of_im_pos hy,UpperHalfPlane.ofComplex_apply_of_im_pos hy']
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> field_simp
  | coe c =>
    refine ⟨width q σ,p*width q δ,(c.val:ℝ)/(p*width q δ),width_pos q σ,
      Nat.mul_pos hp (width_pos q δ),?_⟩
    intro x y hy
    have hy' : 0 < ((width q σ:ℝ)/((p*width q δ:ℕ):ℝ)*y) := by
      push_cast
      positivity
    apply UpperHalfPlane.ext
    rw [PrimeHeckeAction.finite_point,CuspScalingTransition.dilation_coe,
      CuspScalingTransition.dilation_coe,
      UpperHalfPlane.ofComplex_apply_of_im_pos hy,UpperHalfPlane.ofComplex_apply_of_im_pos hy']
    have hinv : (p:ℂ)⁻¹ = (((p:ℝ)⁻¹:ℝ):ℂ) := by simp only [ofReal_inv,ofReal_natCast]
    rw [div_eq_mul_inv,hinv]
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,
      Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
      Nat.cast_mul,zero_mul,mul_zero,add_zero,sub_zero]
      <;> field_simp <;> ring

/-- Every actual Hecke branch has an integral image cusp and an exact positive rational affine chart. -/
theorem exists_affine (σ : PrimeHeckeRepresentatives.SL2) (i : Index p) :
    ∃ δ : PrimeHeckeRepresentatives.SL2, ∃ A B : ℕ, ∃ b : ℝ,
      0 < A ∧ 0 < B ∧ ∀ (x y : ℝ), 0 < y →
      PrimeHeckeAction.real p i • (scaling q σ • UpperHalfPlane.ofComplex (⟨x,y⟩:ℂ)) =
      scaling q δ • UpperHalfPlane.ofComplex (⟨(A:ℝ)/B*x+b,(A:ℝ)/B*y⟩:ℂ) := by
  obtain ⟨A,B,b,hA,hB,h⟩ := triangular_affine p (q := q) σ (gamma p σ i) (reindex p σ i)
  refine ⟨gamma p σ i,A,B,b,hA,hB,?_⟩
  intro x y hy
  simp only [scaling,← mul_smul,← mul_assoc,real_factorization]
  simp only [mul_assoc,mul_smul]
  rw [h x y hy]

end DirichletWeylBound.PrimeHeckeCuspBranch
