module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRaySmooth
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SplitDirectionGeometry
open ActualSplitRaySmooth
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- Exact tangent of the actual q-scaled unit-circle angular direction. -/
lemma deriv_direction (s : ℝ) :
    deriv (direction q) s=((direction q s).2/(1+s^2),-s*(direction q s).2/(1+s^2)) := by
  have hs : HasDerivAt (fun x : ℝ=>1+x^2) (2*s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  have hr := hs.sqrt (show 1+s^2≠0 by positivity)
  have hscale : HasDerivAt (ActualSplitRayTail.scale q)
      ((q:ℝ)*(2*s/(2*Real.sqrt (1+s^2)))) s := by
    exact hr.const_mul (q:ℝ)
  have H := ((hasDerivAt_id s).div hscale (ActualSplitRayTail.scale_pos (q:=q) s).ne').prodMk
    ((hasDerivAt_const s (1:ℝ)).div hscale (ActualSplitRayTail.scale_pos (q:=q) s).ne')
  change HasDerivAt (direction q) _ s at H
  rw [H.deriv]
  have hq : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hroot : Real.sqrt (1+s^2)≠0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqrt : Real.sqrt (1+s^2)^2=1+s^2 := Real.sq_sqrt (by positivity)
  apply Prod.ext <;> simp only [direction,ActualSplitRayTail.scale,id_eq]
  · field_simp
    rw [hsqrt]
    ring
  · field_simp
    rw [hsqrt]
    ring

lemma deriv2_direction (s : ℝ) :
    deriv (deriv (direction q)) s=
      (-3*s*(direction q s).2/(1+s^2)^2,(2*s^2-1)*(direction q s).2/(1+s^2)^2) := by
  have heq : deriv (direction q)=(fun x=>((direction q x).2/(1+x^2),-x*(direction q x).2/(1+x^2))) :=
    funext (deriv_direction (q:=q))
  have hdir := ((contDiff_direction (q:=q)).differentiable (by simp) s).hasDerivAt
  rw [deriv_direction] at hdir
  have hv : HasDerivAt (fun x=>(direction q x).2) (-s*(direction q s).2/(1+s^2)) s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hdir
  have hs : HasDerivAt (fun x : ℝ=>1+x^2) (2*s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  have H := (hv.div hs (show 1+s^2≠0 by positivity)).prodMk
    (((hasDerivAt_id s).neg.mul hv).div hs (show 1+s^2≠0 by positivity))
  change HasDerivAt (fun x=>((direction q x).2/(1+x^2),-x*(direction q x).2/(1+x^2))) _ s at H
  rw [heq,H.deriv]
  apply Prod.ext <;> simp only [Pi.neg_apply,Pi.mul_apply,id_eq]
  · field_simp;ring
  · field_simp;ring

/-- Actual circular curvature, with every q/angular scale retained. -/
lemma curvature (s : ℝ) :
    (1+s^2) • deriv (deriv (direction q)) s+(2*s) • deriv (direction q) s=
      (-(1+s^2)⁻¹) • direction q s := by
  rw [deriv2_direction,deriv_direction]
  have hd : (direction q s).1=s*(direction q s).2 := by simp [direction,div_eq_mul_inv]
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · rw [hd];field_simp;ring
  · field_simp;ring

/-- The sum of radial and angular metric tensors is the actual height factor squared. -/
lemma metric (s : ℝ) :
    (1+s^2)*(deriv (direction q) s).1^2+(direction q s).1^2/(1+s^2)=(direction q s).2^2 ∧
    (1+s^2)*(deriv (direction q) s).1*(deriv (direction q) s).2+
      (direction q s).1*(direction q s).2/(1+s^2)=0 ∧
    (1+s^2)*(deriv (direction q) s).2^2+(direction q s).2^2/(1+s^2)=(direction q s).2^2 := by
  rw [deriv_direction]
  have hd : (direction q s).1=s*(direction q s).2 := by simp [direction,div_eq_mul_inv]
  simp only [hd]
  constructor
  · field_simp
  constructor
  · field_simp;ring
  · field_simp;ring

end DirichletWeylBound.SplitDirectionGeometry
