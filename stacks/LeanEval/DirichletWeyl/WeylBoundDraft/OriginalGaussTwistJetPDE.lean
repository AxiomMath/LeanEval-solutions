module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalGaussTwistMixedJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierBesselClassicalPDE

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalGaussTwistJetPDE
open Complex UpperHalfPlane Set
open EffectiveNebentypus AutomorphicLaplacian OriginalGaussTwistMixedJets
open FourierBesselSmoothSynthesis OriginalCuspBesselSeries
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

/-- The literal finite Gauss twist obeys the genuine original Maass PDE at every positive point. -/
lemma jet_eigen {p : ℝ×ℝ} (hp : 0<p.2) :
    -(p.2:ℂ)^2*(jet χ u lam he hc 2 0 p+jet χ u lam he hc 0 2 p)=
      (lam:ℂ)*jet χ u lam he hc 0 0 p := by
  have hcoef := OriginalCuspBesselSmooth.coefficient_subexponential χ u lam he
    (FrickeSmoothRepresentative.index q) (FrickeSmoothRepresentative.singular χ)
  have hsqrt : (Complex.sqrt (1/4-(lam:ℂ)))^2=1/4-(lam:ℂ) :=
    Complex.cpow_nat_inv_pow _ (by norm_num : (2:ℕ)≠0)
  simp only [jet,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hpa : 0<(p+displacement χ u lam he hc a).2 := by
    simpa only [displacement,Prod.snd_add,add_zero] using hp
  have H := FourierBesselClassicalPDE.synthesis_eigen (Complex.sqrt (1/4-(lam:ℂ))) hcoef
    (p+displacement χ u lam he hc a) hpa
  rw [EisensteinLaplacian.hyperbolicLaplacian,
    FourierBesselClassicalPDE.partial_xx _ hcoef _ hpa,
    FourierBesselClassicalPDE.partial_yy _ hcoef _ hpa,hsqrt,sub_sub_cancel] at H
  rw [Prod.eta] at H
  have hheight : (p+displacement χ u lam he hc a).2=p.2 := by
    simp only [displacement,Prod.snd_add,add_zero]
  rw [hheight,synthesis] at H
  linear_combination coefficientWeight χ a*H

end DirichletWeylBound.OriginalGaussTwistJetPDE
