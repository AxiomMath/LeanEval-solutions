module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayRadial
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistJetPDE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSplitRayMomentIdentities
open Complex UpperHalfPlane MeasureTheory Set
open EffectiveNebentypus AutomorphicLaplacian ActualSplitRaySmooth ActualSplitRayDomination
open ActualSplitRayMoments ActualSplitRayRadial OriginalGaussTwistMixedJets
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

lemma moment_eq_power_pulledJet (n h k : ℕ) (s : ℝ) :
    moment χ u lam he hc (n+1) h k s=
      ∫t : ℝ in Ioi 1,(t:ℂ)^n*pulledJet χ u lam he hc h k t s := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [tailJet,pow_succ]
  have ht' : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one ht))
  field_simp

/-- Integrated original Maass PDE for the actual polynomially weighted upper-tail moments. -/
lemma pde (s : ℝ) :
    ((direction q s).2:ℂ)^2*(moment χ u lam he hc 2 2 0 s+moment χ u lam he hc 2 0 2 s)=
      -(lam:ℂ)*moment χ u lam he hc 0 0 0 s := by
  rw [moment_eq_power_pulledJet χ u lam he hc 1 2 0 s,
    moment_eq_power_pulledJet χ u lam he hc 1 0 2 s,←integral_add
      (integrableOn_power_pulledJet χ u lam he hc 1 2 0 s)
      (integrableOn_power_pulledJet χ u lam he hc 1 0 2 s),←integral_const_mul,moment,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0<t := lt_trans zero_lt_one ht
  have H := OriginalGaussTwistJetPDE.jet_eigen χ u lam he hc
    (show 0<(t • direction q s).2 from mul_pos ht0 (direction_im_pos (q:=q) s))
  change -((t*(direction q s).2:ℝ):ℂ)^2*
    (pulledJet χ u lam he hc 2 0 t s+pulledJet χ u lam he hc 0 2 t s)=
      (lam:ℂ)*pulledJet χ u lam he hc 0 0 t s at H
  dsimp only
  rw [tailJet,pow_zero,one_mul,pow_one]
  have ht' : (t:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  push_cast at H
  field_simp
  linear_combination -H

/-- Vanishing radial flux expressed entirely in genuine original tail moments. -/
lemma flux (hR : OriginalReflection.operator χ u.val=u.val) (s : ℝ) :
    ((direction q s).1:ℂ)*moment χ u lam he hc 1 1 0 s+
    ((direction q s).2:ℂ)*moment χ u lam he hc 1 0 1 s+
    ((direction q s).1:ℂ)^2*moment χ u lam he hc 2 2 0 s+
    2*((direction q s).1:ℂ)*((direction q s).2:ℂ)*moment χ u lam he hc 2 1 1 s+
    ((direction q s).2:ℂ)^2*moment χ u lam he hc 2 0 2 s=0 := by
  have H := integral_radialFluxDerivative χ u lam he hc hR s
  rw [moment_eq_power_pulledJet χ u lam he hc 0 1 0 s,
    moment_eq_power_pulledJet χ u lam he hc 0 0 1 s,
    moment_eq_power_pulledJet χ u lam he hc 1 2 0 s,
    moment_eq_power_pulledJet χ u lam he hc 1 1 1 s,
    moment_eq_power_pulledJet χ u lam he hc 1 0 2 s]
  simp only [←integral_const_mul]
  have ha := (integrableOn_power_pulledJet χ u lam he hc 0 1 0 s).const_mul (((direction q s).1:ℂ))
  have hb := (integrableOn_power_pulledJet χ u lam he hc 0 0 1 s).const_mul (((direction q s).2:ℂ))
  have h3 := (integrableOn_power_pulledJet χ u lam he hc 1 2 0 s).const_mul (((direction q s).1:ℂ)^2)
  have hd := (integrableOn_power_pulledJet χ u lam he hc 1 1 1 s).const_mul (2*((direction q s).1:ℂ)*((direction q s).2:ℂ))
  have h5 := (integrableOn_power_pulledJet χ u lam he hc 1 0 2 s).const_mul (((direction q s).2:ℂ)^2)
  have hab := ha.add hb
  simp only [Pi.add_def] at hab
  have habc := hab.add h3
  simp only [Pi.add_def] at habc
  have habcd := habc.add hd
  simp only [Pi.add_def] at habcd
  rw [←integral_add ha hb,←integral_add hab h3,←integral_add habc hd,←integral_add habcd h5]
  rw [←H]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [Pi.add_apply,pow_zero,one_mul,pow_one,radialFirst,radialSecond,EisensteinSpatialKernel.gradient_apply]
  ring

end DirichletWeylBound.ActualSplitRayMomentIdentities
