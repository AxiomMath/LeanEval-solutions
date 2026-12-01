module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualSplitRayDifferentiation
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalOddCentralPeriod
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualSplitRayCentralSlope
open Complex UpperHalfPlane MeasureTheory Set
open EffectiveNebentypus AutomorphicLaplacian ActualSplitRaySmooth ActualSplitRayDomination
open OriginalGaussTwistMixedJets SelfFrickeProfiles
open scoped ContDiff Topology
variable {q : ℕ} [NeZero q]

omit [NeZero q] in
lemma direction_zero : direction q 0=(0,1/(q:ℝ)) := by
  simp [direction,ActualSplitRayTail.scale]

lemma deriv_direction_zero : deriv (direction q) 0=(1/(q:ℝ),0) := by
  have hsq : HasDerivAt (fun s : ℝ=>1+s^2) 0 0 := by
    exact ((hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).pow 2)).congr_deriv (by norm_num)
  have hr := hsq.sqrt (by norm_num : 1+(0:ℝ)^2≠0)
  have hscale : HasDerivAt (ActualSplitRayTail.scale q) 0 0 := by
    change HasDerivAt (fun s : ℝ=>(q:ℝ)*Real.sqrt (1+s^2)) 0 0
    exact (hr.const_mul (q:ℝ)).congr_deriv (by norm_num)
  have H := ((hasDerivAt_id (0:ℝ)).div hscale (ActualSplitRayTail.scale_pos (q:=q) 0).ne').prodMk
    ((hasDerivAt_const (0:ℝ) (1:ℝ)).div hscale (ActualSplitRayTail.scale_pos (q:=q) 0).ne')
  have hq : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  change HasDerivAt (direction q) _ 0 at H
  simpa [ActualSplitRayTail.scale,pow_two,hq] using H.deriv

variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

lemma jet_horizontal {y : ℝ} (hy : 0<y) :
    jet χ u lam he hc 1 0 (0,y)=horizontal (OriginalGaussTwist.function χ u lam he) y := by
  have H := (hasFDerivAt_jet χ u lam he hc 0 0 hy).comp_hasDerivAt 0
    ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) y))
  have hfun : (fun x : ℝ=>jet χ u lam he hc 0 0 (x,y))=
      (fun x : ℝ=>OriginalGaussTwist.function χ u lam he (ofComplex (⟨x,y⟩:ℂ))) :=
    funext (fun x=>jet_zero χ u lam he hc hy)
  change HasDerivAt (fun x : ℝ=>jet χ u lam he hc 0 0 (x,y))
    (EisensteinSpatialKernel.gradient (jet χ u lam he hc 1 0 (0,y))
      (jet χ u lam he hc 0 1 (0,y)) (1,0)) 0 at H
  rw [hfun] at H
  have hz : (⟨0,y⟩:ℂ)=Complex.I*y := by apply Complex.ext <;> simp
  rw [horizontal,←hz,FrickeHorizontalDerivative.D_horizontal (OriginalGaussTwist.smooth χ u lam he) 0 y hy,H.deriv]
  simp [EisensteinSpatialKernel.gradient_apply]

lemma tailDerivative_zero {t : ℝ} (ht : 0<t) :
    tailDerivative χ u lam he hc 0 0 t 0=
      (q:ℂ)⁻¹*horizontal (OriginalGaussTwist.function χ u lam he) (t/(q:ℝ)) := by
  rw [tailDerivative,deriv_direction_zero,EisensteinSpatialKernel.gradient_apply]
  simp only [Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_natCast,one_div,Complex.ofReal_inv]
  congr 1
  rw [pulledJet,direction_zero]
  have hp : t • ((0:ℝ),1/(q:ℝ))=(0,t/(q:ℝ)) := by
    apply Prod.ext <;> simp [div_eq_mul_inv]
  rw [hp]
  exact jet_horizontal χ u lam he hc (div_pos ht (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)))

include hc in
lemma period_eq_tail (hχ : χ (-1)= -1) :
    OriginalOddCentralPeriod.period χ u lam he=
      2*∫t : ℝ in Ioi 1,(q:ℂ)⁻¹*horizontal (OriginalGaussTwist.function χ u lam he) (t/(q:ℝ)) := by
  let F := OriginalGaussTwist.function χ u lam he
  let G : ℝ→ℂ := fun t=>oddAxis F (t/(q:ℝ))
  have hq : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqi : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hi : MellinConvergent (oddAxis F) 0 := by
    have H := OriginalTwistAnalytic.integrable χ u lam he hc true (1/2)
    simpa only [MellinConvergent,zero_sub,Complex.cpow_neg_one,smul_eq_mul,
      SelfFrickeCompletion.profile,↓reduceIte,show (1/2:ℂ)-3/2= -1 by ring,mul_comm] using H
  have hgi : IntegrableOn (fun t : ℝ=>(t:ℂ)⁻¹*G t) (Ioi 0) := by
    have H := (MellinConvergent.comp_mul_left (inv_pos.mpr hq)).mpr hi
    simpa only [MellinConvergent,zero_sub,Complex.cpow_neg_one,smul_eq_mul,G,div_eq_mul_inv,mul_comm] using H
  have hginv (t : ℝ) (ht : 0<t) : G (1/t)=G t := by
    have H := SelfFrickeProfiles.oddAxis_inversion (q:=q) (OriginalGaussTwist.smooth χ u lam he)
      (OriginalGaussTwistSymmetry.fricke χ u lam he hc) (div_pos ht hq)
    rw [hχ,neg_neg,one_mul] at H
    have hp : 1/((q:ℝ)^2*(t/(q:ℝ)))=(1/t)/(q:ℝ) := by field_simp
    rw [hp] at H
    exact H
  have heq : (∫t : ℝ in Ioi 0,(t:ℂ)⁻¹*G t)=OriginalOddCentralPeriod.period χ u lam he := by
    have H := mellin_comp_mul_right (oddAxis F) (0:ℂ) (inv_pos.mpr hq)
    simp only [mellin,zero_sub,Complex.cpow_neg_one,smul_eq_mul,neg_zero,Complex.cpow_zero,one_mul] at H
    calc
      _=∫y : ℝ in Ioi 0,(y:ℂ)⁻¹*oddAxis F y := by
        simpa only [G,div_eq_mul_inv] using H
      _=_ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro y hy
        dsimp only [oddAxis]
        rw [←mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hy.ne'),one_mul]
  rw [←heq,MellinSelfInversionHalf.integral_eq_twice G hgi hginv]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change (t:ℂ)⁻¹*(((t/(q:ℝ):ℝ):ℂ)*horizontal F (t/(q:ℝ)))=_
  rw [Complex.ofReal_div,Complex.ofReal_natCast]
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one ht))]
  rfl

include hc in
lemma hasDerivAt_rayPeriod_zero (hχ : χ (-1)= -1)
    (hR : OriginalReflection.operator χ u.val=u.val) :
    HasDerivAt (TernaryThetaRamifiedSplitPeriod.rayPeriod (OriginalGaussTwist.function χ u lam he))
      (OriginalOddCentralPeriod.period χ u lam he) 0 := by
  have H := ActualSplitRayDifferentiation.hasDerivAt_rayPeriod χ u lam he hc hR 0
  rw [period_eq_tail χ u lam he hc hχ]
  convert H using 1
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  exact (tailDerivative_zero χ u lam he hc (lt_trans zero_lt_one ht)).symm

/-- Literal original central value is the initial derivative of the actual split-ray period. -/
lemma basis_hasDerivAt_zero {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) (hk : B.parity k=1) (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    HasDerivAt (TernaryThetaRamifiedSplitPeriod.rayPeriod
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)))
      (Complex.I*(Real.pi:ℂ)*OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1*
        SelectedGammaUncompletion.gammaPair true (Complex.sqrt (1/4-(B.lam k:ℂ))) (1/2)*B.central k) 0 := by
  have hR : OriginalReflection.operator χ (B.vector k).val=(B.vector k).val := by
    simpa only [OriginalCubicSpectralBasis.Basis.vector,hk,Complex.ofReal_one,one_smul] using B.reflection k
  have H := hasDerivAt_rayPeriod_zero χ (B.vector k) (B.lam k) (B.he k) (B.e k).property hχ hR
  rw [OriginalOddCentralPeriod.basis_period B k hk hχ hρ] at H
  exact H

/-- This is a vanishing equivalence for the original central value, with no sign inference. -/
lemma basis_deriv_zero_iff {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) (hk : B.parity k=1) (hχ : χ (-1)= -1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    deriv (TernaryThetaRamifiedSplitPeriod.rayPeriod
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))) 0=0 ↔ B.central k=0 := by
  have hR : OriginalReflection.operator χ (B.vector k).val=(B.vector k).val := by
    simpa only [OriginalCubicSpectralBasis.Basis.vector,hk,Complex.ofReal_one,one_smul] using B.reflection k
  rw [(hasDerivAt_rayPeriod_zero χ (B.vector k) (B.lam k) (B.he k) (B.e k).property hχ hR).deriv]
  have H := OriginalOddCentralPeriod.period_zero_iff χ (B.vector k) (B.lam k) (B.he k) hχ (B.positive k) hρ
  simpa only [OriginalCubicSpectralBasis.Basis.central,hk,Complex.ofReal_one] using H

end DirichletWeylBound.ActualSplitRayCentralSlope
