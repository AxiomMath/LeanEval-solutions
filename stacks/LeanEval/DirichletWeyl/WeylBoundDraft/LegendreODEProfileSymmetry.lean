module
public import LeanEval.DirichletWeyl.WeylBoundDraft.LegendreODEInitialUniqueness

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.LegendreODEProfileSymmetry
open Complex LegendreODEProfiles LegendreODEInitialUniqueness
open scoped ContDiff

lemma U_even (L s : ℝ) : U L (-s)=U L s := by
  have H : (fun s=>U L (-s))=U L :=
    eq_of_initial ((U_smooth L).comp contDiff_id.neg) (U_smooth L)
      (reflect (U_ode L)) (U_ode L) (by simp only [neg_zero])
      (by rw [deriv_comp_neg,neg_zero,(U_initial L).2,neg_zero])
  exact congrFun H s

lemma V_odd (L s : ℝ) : V L (-s)= -V L s := by
  have H : (fun s=>V L (-s))=(fun s=>(-1:ℂ)*V L s) :=
    eq_of_initial ((V_smooth L).comp contDiff_id.neg) (contDiff_const.mul (V_smooth L))
      (reflect (V_ode L)) (scale (V_smooth L) (V_ode L) (-1))
      (by simp only [neg_zero,(V_initial L).1,mul_zero])
      (by simp only [deriv_comp_neg,neg_zero,deriv_scale (V_smooth L),(V_initial L).2,mul_one])
  simpa only [neg_one_mul] using congrFun H s

lemma U_star (L s : ℝ) : star (U L s)=U L s := by
  have hs : ContDiff ℝ ∞ (fun s=>star (U L s)) := Complex.conjCLE.contDiff.comp (U_smooth L)
  have H : (fun s=>star (U L s))=U L :=
    eq_of_initial hs (U_smooth L) (conjugate (U_ode L)) (U_ode L)
      (by simp only [(U_initial L).1,star_one])
      (by simp only [deriv.star,(U_initial L).2,star_zero])
  exact congrFun H s

lemma V_star (L s : ℝ) : star (V L s)=V L s := by
  have hs : ContDiff ℝ ∞ (fun s=>star (V L s)) := Complex.conjCLE.contDiff.comp (V_smooth L)
  have H : (fun s=>star (V L s))=V L :=
    eq_of_initial hs (V_smooth L) (conjugate (V_ode L)) (V_ode L)
      (by simp only [(V_initial L).1,star_zero])
      (by simp only [deriv.star,(V_initial L).2,star_one])
  exact congrFun H s

lemma U_real (L s : ℝ) : (U L s).im=0 := by
  have H := congrArg Complex.im (U_star L s)
  simp only [Complex.star_def,Complex.conj_im] at H
  linarith

lemma V_real (L s : ℝ) : (V L s).im=0 := by
  have H := congrArg Complex.im (V_star L s)
  simp only [Complex.star_def,Complex.conj_im] at H
  linarith

end DirichletWeylBound.LegendreODEProfileSymmetry
