module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeImaginaryAxis
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.ConformalLaplacian
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeHorizontalDerivative
open Complex UpperHalfPlane CompactEuclideanGreen CompactQuotientGreen
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- Literal first derivative of the Fricke coordinate map at a positive imaginary point. -/
lemma deriv_action {y : ℝ} (hy : 0<y) :
    deriv (fun z : ℂ => ((FrickeMatrix.W q • ofComplex z : ℍ):ℂ)) (Complex.I*y)=
      ((-1/((q:ℝ)*y^2):ℝ):ℂ) := by
  let z : ℍ := ⟨Complex.I*y,by simpa using hy⟩
  have h := UpperHalfPlane.deriv_smul (FrickeMatrix.det_pos q) z
  change deriv (fun z : ℂ => ((FrickeMatrix.W q • ofComplex z : ℍ):ℂ)) (Complex.I*y)=_ at h
  rw [h,FrickeMatrix.det_W]
  simp only [UpperHalfPlane.denom,FrickeMatrix.W_val,Matrix.of_apply,Matrix.cons_val_one,
    Matrix.cons_val_zero,Matrix.cons_val_fin_one,ofReal_zero,add_zero]
  change (q:ℂ)/((q:ℂ)*(Complex.I*(y:ℂ)))^2=((-1/((q:ℝ)*y^2):ℝ):ℂ)
  push_cast
  have hq : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hy' : (y:ℂ)≠0 := ofReal_ne_zero.mpr hy.ne'
  field_simp
  simp [Complex.I_sq]

/-- Coordinate directional derivative equals the actual derivative of the horizontal restriction. -/
lemma D_horizontal {F : ℍ → ℂ} (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (x y : ℝ) (hy : 0<y) :
    D (coord F) 1 (⟨x,y⟩:ℂ)=deriv (fun a : ℝ => F (ofComplex (⟨a,y⟩:ℂ))) x := by
  have hd := (hF.contDiffAt (upper_open.mem_nhds (show (⟨x,y⟩:ℂ)∈CompactPoincareSeries.upper from hy))).differentiableAt (by simp)
  have hcurve : HasDerivAt (fun a : ℝ => (⟨a,y⟩:ℂ)) (1:ℂ) x := by
    have hreal : HasDerivAt (fun a : ℝ => (a:ℂ)) (1:ℂ) x := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
    have hfun : (fun a : ℝ => (⟨a,y⟩:ℂ)) = fun a : ℝ => (a:ℂ) + Complex.I*y := by
      funext a
      apply Complex.ext <;> simp
    rw [hfun]
    exact hreal.add_const (Complex.I*y)
  exact (hd.hasFDerivAt.comp_hasDerivAt x hcurve).deriv.symm

/-- Genuine real directional chain rule gives the negative Fricke horizontal factor. -/
lemma D_mate {F G : ℍ → ℂ} (hF : ContDiffOn ℝ ∞ (coord F) CompactPoincareSeries.upper)
    (hG : ∀ z, G z=F (FrickeMatrix.W q • z)) {y : ℝ} (hy : 0<y) :
    D (coord G) 1 (Complex.I*y)=(-1/((q:ℝ)*y^2):ℝ) •
      D (coord F) 1 (Complex.I*((1/((q:ℝ)*y):ℝ):ℂ)) := by
  let m : ℂ → ℂ := fun z => ((FrickeMatrix.W q • ofComplex z : ℍ):ℂ)
  have hcoord : coord G=coord F ∘ m := by
    funext z
    simp only [coord,Function.comp_def,m,ofComplex_apply,hG]
  let z : ℍ := ⟨Complex.I*y,by simpa using hy⟩
  have hm : DifferentiableAt ℂ m (Complex.I*y) :=
    (UpperHalfPlane.analyticAt_smul (FrickeMatrix.det_pos q) z).differentiableAt
  have hpos : 0<(m (Complex.I*y)).im := (FrickeMatrix.W q • ofComplex (Complex.I*y)).im_pos
  have hf := (hF.contDiffAt (upper_open.mem_nhds hpos)).differentiableAt (by simp)
  rw [hcoord,ConformalLaplacian.D_comp hf hm,deriv_action hy,mul_one]
  have he : m (Complex.I*y)=Complex.I*((1/((q:ℝ)*y):ℝ):ℂ) := by
    dsimp only [m]
    rw [FrickeImaginaryAxis.action hy,ofComplex_apply_of_im_pos]
    simpa using one_div_pos.mpr (mul_pos FrickeImaginaryAxis.level_pos hy)
  rw [he]
  rw [show ((-1/((q:ℝ)*y^2):ℝ):ℂ)=(-1/((q:ℝ)*y^2):ℝ) • (1:ℂ) by simp, map_smul]
  rfl

end DirichletWeylBound.FrickeHorizontalDerivative
