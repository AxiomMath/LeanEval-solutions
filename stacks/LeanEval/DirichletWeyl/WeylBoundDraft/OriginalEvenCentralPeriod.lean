module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCubicSpectralBasis
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassStrictSpectralOrder
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCentralGammaPositive

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEvenCentralPeriod
open Complex UpperHalfPlane MeasureTheory Set
open EffectiveNebentypus AutomorphicLaplacian SelfFrickeProfiles
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

/-- The actual unweighted central axis period of the original Gauss twist. -/
def period : ℂ := ∫ y : ℝ in Ioi 0, (y:ℂ)⁻¹*axis (OriginalGaussTwist.function χ u lam he) y

lemma central_integrand (F : ℍ→ℂ) (y : ℝ) :
    axis F y*(y:ℂ)^((1/2:ℂ)-3/2)=(y:ℂ)⁻¹*axis F y := by
  rw [show (1/2:ℂ)-3/2= -1 by ring,Complex.cpow_neg_one,mul_comm]

lemma integrable (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ) :
    IntegrableOn (fun y : ℝ=>(y:ℂ)⁻¹*axis (OriginalGaussTwist.function χ u lam he) y) (Ioi 0) := by
  have h := OriginalTwistAnalytic.integrable χ u lam he hc false (1/2)
  apply h.congr_fun _ measurableSet_Ioi
  intro y _
  simpa only [SelfFrickeCompletion.profile,Bool.false_eq_true,ite_false] using
    central_integrand (OriginalGaussTwist.function χ u lam he) y

/-- At the centre the conductor power in the raw Mellin integral is exactly one. -/
lemma completed (hχ : χ (-1)=1) :
    OriginalTwistCompletion.completed χ u lam he 1 (1/2)=
      MaassMellinNormalization.evenScale q (OriginalHeckeCoefficients.coefficient χ u lam he 1)*
        period χ u lam he := by
  have hp : MellinParitySelection.odd (χ (-1)) 1=false := by
    norm_num [MellinParitySelection.odd,hχ]
  unfold OriginalTwistCompletion.completed SelectedFrickeCompletion.normalized
  rw [hp]
  simp only [SelectedFrickeCompletion.scale,MaassMellinCompletion.completed,
    sub_self,Complex.cpow_zero,one_mul,SelfFrickeCompletion.profile,Bool.false_eq_true,ite_false]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun y _=>central_integrand _ y)

/-- Exact original even central value as a convergent unweighted period.
The q factors cancel; no sign or nonvanishing of the period is asserted. -/
lemma period_eq (hχ : χ (-1)=1) (hL : 0<lam)
    (hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0) :
    period χ u lam he=
      (OriginalHeckeCoefficients.coefficient χ u lam he 1/2)*
        SelectedGammaUncompletion.gammaPair false (Complex.sqrt (1/4-(lam:ℂ))) (1/2)*
        OriginalTwistCompletion.LFunction χ u lam he 1 (1/2) := by
  have hp : MellinParitySelection.odd (χ (-1)) 1=false := by
    norm_num [MellinParitySelection.odd,hχ]
  have hr := SelectedGammaUncompletion.recomplete q false (Complex.sqrt (1/4-(lam:ℂ)))
    (OriginalTwistCompletion.completed χ u lam he 1)
    (show |(Complex.sqrt (1/4-(lam:ℂ))).re|<(1/2:ℂ).re by
      simpa using MaassStrictSpectralOrder.sqrt_bound hL)
  have hLdef : OriginalTwistCompletion.LFunction χ u lam he 1=
      SelectedGammaUncompletion.uncomplete q false (Complex.sqrt (1/4-(lam:ℂ)))
        (OriginalTwistCompletion.completed χ u lam he 1) := by
    simp only [OriginalTwistCompletion.LFunction,hp]
  rw [←hLdef,completed χ u lam he hχ] at hr
  have hq : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hroot : (q:ℂ)^(1/2:ℂ)=(Real.sqrt q:ℂ) := by
    have h := MaassGammaPair.conductor_shift hq (1/2)
    simpa only [sub_self,Complex.cpow_zero,mul_one,Complex.ofReal_natCast] using h.symm
  rw [hroot,MaassMellinNormalization.evenScale] at hr
  have hs : (Real.sqrt q:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  field_simp at hr
  rw [show ((1-4*(lam:ℂ))/4)=(1/4-(lam:ℂ)) by ring] at hr
  linear_combination -hr/2

lemma gammaPair_ne_zero (hL : 0<lam) :
    SelectedGammaUncompletion.gammaPair false (Complex.sqrt (1/4-(lam:ℂ))) (1/2)≠0 := by
  have h := SelectedCentralGammaPositive.canonical false hL
  intro hz
  rw [hz,Complex.zero_re] at h
  exact (lt_irrefl 0) h.2

/-- Vanishing equivalence uses the actual nonzero Gamma pair, not positivity of a norm. -/
lemma period_zero_iff (hχ : χ (-1)=1) (hL : 0<lam)
    (hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0) :
    period χ u lam he=0 ↔ OriginalTwistCompletion.LFunction χ u lam he 1 (1/2)=0 := by
  rw [period_eq χ u lam he hχ hL hρ]
  exact mul_eq_zero_iff_left (mul_ne_zero (div_ne_zero hρ (by norm_num))
    (gammaPair_ne_zero lam hL))

/-- Actual basis consumer, with the original central definition and every positive eigenvalue. -/
lemma basis_period {χ : DirichletCharacter ℂ q} (B : OriginalCubicSpectralBasis.Basis χ)
    (k : B.ι) (hk : B.parity k=1) (hχ : χ (-1)=1)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1≠0) :
    period χ (B.vector k) (B.lam k) (B.he k)=
      (OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1/2)*
        SelectedGammaUncompletion.gammaPair false (Complex.sqrt (1/4-(B.lam k:ℂ))) (1/2)*
        B.central k := by
  have h := period_eq χ (B.vector k) (B.lam k) (B.he k) hχ (B.positive k) hρ
  simpa only [OriginalCubicSpectralBasis.Basis.central,hk,Complex.ofReal_one] using h

end DirichletWeylBound.OriginalEvenCentralPeriod
