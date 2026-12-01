module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayMomentIdentities
public import LeanEval.DirichletWeyl.WeylBoundDraft.SplitDirectionGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.PolarMomentODEAlgebra

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSplitRayMomentODE
open Complex UpperHalfPlane MeasureTheory Set
open EffectiveNebentypus AutomorphicLaplacian ActualSplitRaySmooth ActualSplitRayMoments
open scoped ContDiff
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

lemma second_derivative (s : ℝ) :
    deriv (deriv (moment χ u lam he hc 0 0 0)) s=
      ((deriv (deriv (direction q)) s).1:ℂ)*moment χ u lam he hc 1 1 0 s+
      ((deriv (deriv (direction q)) s).2:ℂ)*moment χ u lam he hc 1 0 1 s+
      ((deriv (direction q) s).1:ℂ)^2*moment χ u lam he hc 2 2 0 s+
      2*((deriv (direction q) s).1:ℂ)*((deriv (direction q) s).2:ℂ)*moment χ u lam he hc 2 1 1 s+
      ((deriv (direction q) s).2:ℂ)^2*moment χ u lam he hc 2 0 2 s := by
  have hd := ((contDiff_infty_iff_deriv.mp (contDiff_direction (q:=q))).2.differentiable (by simp) s).hasDerivAt
  have hx : HasDerivAt (fun x=>(deriv (direction q) x).1) (deriv (deriv (direction q)) s).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
  have hy : HasDerivAt (fun x=>(deriv (direction q) x).2) (deriv (deriv (direction q)) s).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
  have H := (hx.ofReal_comp.mul (hasDerivAt_moment χ u lam he hc 1 1 0 s)).add
    (hy.ofReal_comp.mul (hasDerivAt_moment χ u lam he hc 1 0 1 s))
  have heq : deriv (moment χ u lam he hc 0 0 0)=
      (fun x=>((deriv (direction q) x).1:ℂ)*moment χ u lam he hc 1 1 0 x+
        ((deriv (direction q) x).2:ℂ)*moment χ u lam he hc 1 0 1 x) :=
    funext (fun x=>(hasDerivAt_moment χ u lam he hc 0 0 0 x).deriv)
  change HasDerivAt (fun x=>((deriv (direction q) x).1:ℂ)*moment χ u lam he hc 1 1 0 x+
        ((deriv (direction q) x).2:ℂ)*moment χ u lam he hc 1 0 1 x) _ s at H
  rw [heq,H.deriv]
  ring

/-- The actual upper-tail moment satisfies the homogeneous angular Maass ODE. -/
lemma moment_ode (hR : OriginalReflection.operator χ u.val=u.val) (s : ℝ) :
    ((1+s^2:ℝ):ℂ)*deriv (deriv (moment χ u lam he hc 0 0 0)) s+
      (2*s:ℂ)*deriv (moment χ u lam he hc 0 0 0) s+
      (lam:ℂ)*moment χ u lam he hc 0 0 0 s=0 := by
  have hcR := SplitDirectionGeometry.curvature (q:=q) s
  have hcx := congrArg Prod.fst hcR
  have hcy := congrArg Prod.snd hcR
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hcx hcy
  have hcxC := congrArg Complex.ofReal hcx
  have hcyC := congrArg Complex.ofReal hcy
  push_cast at hcxC hcyC
  obtain ⟨hxx,hxy,hyy⟩ := SplitDirectionGeometry.metric (q:=q) s
  have hxxC := congrArg Complex.ofReal hxx
  have hxyC := congrArg Complex.ofReal hxy
  have hyyC := congrArg Complex.ofReal hyy
  push_cast at hxxC hxyC hyyC
  have H := PolarMomentODEAlgebra.eliminate (1+(s:ℂ)^2) (s:ℂ)
    ((direction q s).1:ℂ) ((direction q s).2:ℂ)
    ((deriv (direction q) s).1:ℂ) ((deriv (direction q) s).2:ℂ)
    ((deriv (deriv (direction q)) s).1:ℂ) ((deriv (deriv (direction q)) s).2:ℂ)
    (moment χ u lam he hc 1 1 0 s) (moment χ u lam he hc 1 0 1 s)
    (moment χ u lam he hc 2 2 0 s) (moment χ u lam he hc 2 1 1 s)
    (moment χ u lam he hc 2 0 2 s) (moment χ u lam he hc 0 0 0 s) (lam:ℂ)
    hcxC hcyC hxxC hxyC hyyC
    (ActualSplitRayMomentIdentities.flux χ u lam he hc hR s)
    (ActualSplitRayMomentIdentities.pde χ u lam he hc s)
  rw [second_derivative χ u lam he hc s,(hasDerivAt_moment χ u lam he hc 0 0 0 s).deriv]
  simpa only [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow] using H

include hc in
/-- Literal original whole-ray period, with genuine smoothness and both radial endpoints discharged. -/
lemma rayPeriod_ode (hR : OriginalReflection.operator χ u.val=u.val) (s : ℝ) :
    let A := TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ u lam he)
    ((1+s^2:ℝ):ℂ)*deriv (deriv A) s+(2*s:ℂ)*deriv A s+(lam:ℂ)*A s=0 := by
  have heq : TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ u lam he)=
      (fun x=>2*moment χ u lam he hc 0 0 0 x) := by
    funext x
    rw [ActualSplitRayTail.rayPeriod_eq_tail χ u lam he hc hR x]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change (t:ℂ)⁻¹*ActualSplitRayTail.profile χ u lam he x t=
      (t:ℂ)^0*((t:ℂ)⁻¹*ActualSplitRaySmooth.pulledJet χ u lam he hc 0 0 t x)
    rw [pow_zero,one_mul,ActualSplitRaySmooth.pulledJet_zero χ u lam he hc x (lt_trans zero_lt_one ht)]
  dsimp only
  rw [heq]
  have hd : deriv (fun x=>2*moment χ u lam he hc 0 0 0 x)=
      (fun x=>2*deriv (moment χ u lam he hc 0 0 0) x) := by
    funext x
    exact deriv_const_mul_field 2
  rw [hd,deriv_const_mul_field]
  linear_combination 2*moment_ode χ u lam he hc hR s

lemma basis_rayPeriod_ode {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) (hk : B.parity k=1) (s : ℝ) :
    let A := TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))
    ((1+s^2:ℝ):ℂ)*deriv (deriv A) s+(2*s:ℂ)*deriv A s+(B.lam k:ℂ)*A s=0 := by
  apply rayPeriod_ode χ (B.vector k) (B.lam k) (B.he k) (B.e k).property
  simpa only [OriginalCubicSpectralBasis.Basis.vector,hk,Complex.ofReal_one,one_smul] using B.reflection k

end DirichletWeylBound.ActualSplitRayMomentODE
