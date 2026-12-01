module
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaMajorant
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.TernaryThetaCoordinates
open Matrix UpperHalfPlane TernaryTraceZero TernaryThetaMajorant

lemma conjugate_toSL2R_inv (z : ℍ) (w : Fin 3→ℝ) :
    conjugate z.toSL2R⁻¹ w=
      ![w 0-z.re*w 2,(w 1+2*z.re*w 0-z.re^2*w 2)/z.im,z.im*w 2] := by
  have hy : Real.sqrt z.im≠0 := (Real.sqrt_pos.mpr z.im_pos).ne'
  have hs : (Real.sqrt z.im)^2=z.im := Real.sq_sqrt z.im_pos.le
  have hm : ((z.toSL2R⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)=
      !![1/Real.sqrt z.im,-(z.re/Real.sqrt z.im);0,Real.sqrt z.im] := by
    rw [Matrix.SpecialLinearGroup.coe_inv,UpperHalfPlane.coe_toSL2R,Matrix.adjugate_fin_two]
    simp
  funext i
  fin_cases i <;> simp only [conjugate,hm]
  · change ((1/Real.sqrt z.im)*Real.sqrt z.im+(-(z.re/Real.sqrt z.im))*0)*w 0+
      (-(z.re/Real.sqrt z.im))*Real.sqrt z.im*w 2-(1/Real.sqrt z.im)*0*w 1=w 0-z.re*w 2
    field_simp
    ring
  · change (1/Real.sqrt z.im)^2*w 1-2*(1/Real.sqrt z.im)*(-(z.re/Real.sqrt z.im))*w 0-
      (-(z.re/Real.sqrt z.im))^2*w 2=(w 1+2*z.re*w 0-z.re^2*w 2)/z.im
    conv_rhs => rw [←hs]
    field_simp
    ring
  · change (Real.sqrt z.im)^2*w 2+2*0*Real.sqrt z.im*w 0-0^2*w 1=z.im*w 2
    rw [hs]
    ring

/-- Explicit majorant in ordinary upper-half-plane coordinates. -/
lemma majorant_coordinates (z : ℍ) (w : Fin 3→ℝ) :
    majorant z w=(w 0-z.re*w 2)^2+
      (w 1+2*z.re*w 0-z.re^2*w 2)^2/(2*z.im^2)+z.im^2*w 2^2/2 := by
  unfold majorant
  rw [conjugate_toSL2R_inv]
  simp [base]
  ring

/-- Global smooth real coordinates z=x+i exp(t), preserving the actual upper-half-plane point. -/
def logPoint (p : ℝ×ℝ) : ℍ := ⟨⟨p.1,Real.exp p.2⟩,Real.exp_pos _⟩

lemma logPoint_re (p : ℝ×ℝ) : (logPoint p).re=p.1 := rfl
lemma logPoint_im (p : ℝ×ℝ) : (logPoint p).im=Real.exp p.2 := rfl

lemma logPoint_surjective : Function.Surjective logPoint := by
  intro z
  refine ⟨(z.re,Real.log z.im),?_⟩
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rfl
  · exact Real.exp_log z.im_pos

lemma continuous_logPoint : Continuous logPoint := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun p : ℝ×ℝ => (⟨p.1,Real.exp p.2⟩ : ℂ))
  have h : Continuous (fun p : ℝ×ℝ => (p.1:ℂ)+(Real.exp p.2:ℂ)*Complex.I) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)).mul continuous_const)
  exact h.congr (fun p => by apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,mul_one,sub_zero,add_zero,zero_add])

/-- Globally smooth coefficient formula, with no extension across a y=0 singularity. -/
def logMajorant (p : ℝ×ℝ) (w : Fin 3→ℝ) : ℝ :=
  (w 0-p.1*w 2)^2+(w 1+2*p.1*w 0-p.1^2*w 2)^2*Real.exp (-2*p.2)/2+
    Real.exp (2*p.2)*w 2^2/2

lemma majorant_logPoint (p : ℝ×ℝ) (w : Fin 3→ℝ) : majorant (logPoint p) w=logMajorant p w := by
  rw [majorant_coordinates]
  have he : Real.exp (2*p.2)=Real.exp p.2^2 := by simpa using Real.exp_nat_mul p.2 2
  simp only [logPoint_re,logPoint_im,logMajorant,neg_mul,Real.exp_neg,he]
  ring

lemma contDiff_logMajorant : ContDiff ℝ ⊤ (fun pw : (ℝ×ℝ)×(Fin 3→ℝ) => logMajorant pw.1 pw.2) := by
  unfold logMajorant
  fun_prop

lemma logMajorant_homogeneous (p : ℝ×ℝ) (r : ℝ) (w : Fin 3→ℝ) :
    logMajorant p (r • w)=r^2*logMajorant p w := by
  simp [logMajorant]
  ring

end DirichletWeylBound.TernaryThetaCoordinates
