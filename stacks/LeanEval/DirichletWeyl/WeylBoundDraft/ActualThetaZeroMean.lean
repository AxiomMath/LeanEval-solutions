module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualThetaGreen
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientEnergy
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalCuspEigenvaluePositive
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaZeroCoefficient

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualThetaZeroMean
open UpperHalfPlane Complex MeasureTheory Filter
open CompactQuotientGreen CompactQuotientEnergy TernaryThetaPrincipalDomain
open EffectiveNebentypus ModularHeightCutoff HyperbolicProductBounds
open scoped ContDiff Topology ComplexConjugate

lemma scaledDerivative_const (c v : ℂ) (z : ℍ) : scaledDerivative (fun _ => c) v z=0 := by
  change (z.im:ℂ)*fderiv ℝ (fun _ : ℂ => c) z v=0
  simp

variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q)
  (u : AutomorphicLaplacian.Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : AutomorphicLaplacian.laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)
  (hc : u.val∈CuspidalZeroModeClosed.closedSubmodule χ)

include hc in
lemma integrable_conjugate : Integrable (fun z => star (OriginalGaussTwist.function χ u lam he z))
    (volume.restrict (domain (q*q))) := by
  simpa only [mul_one] using FiniteTileDecayPairing.integrable (q*q)
    (OriginalGaussTwist.function χ u lam he) (fun _ => (1:ℂ))
    (OriginalGaussTwist.continuous χ u lam he) continuous_const
    (ActualClassicalThetaLift.all_cusp_decay χ u lam he hc) 0 (by
      intro σ
      exact ⟨1,zero_le_one,fun z _ _ => by simp⟩)

include hc in
lemma cutoff_mean {Y : ℝ} (hY : 3 ≤ Y) :
    (∫ z in domain (q*q), star (OriginalGaussTwist.function χ u lam he z)*Delta (cutoff Y) z) =
      (lam:ℂ)*∫ z in domain (q*q), star (OriginalGaussTwist.function χ u lam he z)*cutoff Y z := by
  have h := SubgroupCutoffGreen.green (group (q*q)) hY
    (fun _ => (1:ℂ)) (OriginalGaussTwist.function χ u lam he) contDiffOn_const
    ((OriginalGaussTwist.smooth χ u lam he).of_le (by simp))
    (fun _ _ => rfl) (ActualThetaCutoffGreen.input_invariant χ u lam he hc)
  have hh := h.2.2
  simp only [mul_one,OriginalClassicalGaussTwist.eigen,map_mul,Complex.conj_ofReal] at hh
  calc
    _ = ∫ z in domain (q*q), cutoff Y z*((lam:ℂ)*conj (OriginalGaussTwist.function χ u lam he z)) := by
      simpa only [Complex.star_def,mul_comm,TernaryThetaPrincipalDomain.domain] using hh
    _ = _ := by rw [←integral_const_mul];apply integral_congr_ae;exact ae_of_all _ (fun z => by simp only [Complex.star_def];ring)

include hc in
/-- The literal untruncated zero-vector period has eigenvalue times mean zero. -/
lemma eigenvalue_mul_mean_zero :
    (lam:ℂ)*(∫ z in domain (q*q), star (OriginalGaussTwist.function χ u lam he z))=0 := by
  let G := OriginalGaussTwist.function χ u lam he
  have hG : Continuous G := OriginalGaussTwist.continuous χ u lam he
  have h0 : Integrable (fun z => star (G z)*(1:ℂ)) (volume.restrict (domain (q*q))) := by
    simpa only [mul_one] using integrable_conjugate χ u lam he hc
  have hL : Integrable (fun z => star (G z)*Delta (fun _ => (1:ℂ)) z) (volume.restrict (domain (q*q))) := by
    simp only [Delta_const,mul_zero];exact integrable_zero _ _ _
  have hD (v : ℂ) : Integrable (fun z => star (G z)*scaledDerivative (fun _ => (1:ℂ)) v z)
      (volume.restrict (domain (q*q))) := by
    simp only [scaledDerivative_const,mul_zero];exact integrable_zero _ _ _
  have ht := CutoffGreenLimit.integral_cutoff_tendsto (fun _ => (1:ℂ)) G
    (volume.restrict (domain (q*q))) continuous_const hG h0
  have hLt := CutoffGreenLimit.integral_Delta_cutoff_tendsto (fun _ => (1:ℂ)) G
    (volume.restrict (domain (q*q))) contDiffOn_const hG h0 hL (hD 1) (hD Complex.I)
  simp only [mul_one,Delta_const,mul_zero,integral_zero] at ht hLt
  apply (tendsto_nhds_unique hLt (tendsto_const_nhds.mul ht |>.congr' ?_)).symm
  filter_upwards [eventually_ge_atTop (3:ℝ)] with Y hY
  exact (cutoff_mean χ u lam he hc hY).symm

include hc in
lemma mean_zero (hlam : lam≠0) :
    (∫ z in domain (q*q), star (OriginalGaussTwist.function χ u lam he z))=0 := by
  exact (mul_eq_zero.mp (eigenvalue_mul_mean_zero χ u lam he hc)).resolve_left (by exact_mod_cast hlam)

include hc in
lemma mean_zero_of_first_coefficient
    (hρ : OriginalHeckeCoefficients.coefficient χ u lam he 1≠0) :
    (∫ z in domain (q*q), star (OriginalGaussTwist.function χ u lam he z))=0 :=
  mean_zero χ u lam he hc (OriginalCuspEigenvaluePositive.positive_of_first_coefficient χ u lam he hc hρ).ne'

include hc in
lemma zero_vector_period (hlam : lam≠0) (v : ℝ) :
    TernaryThetaFiberPeriods.vectorPeriod (q*q) (OriginalGaussTwist.function χ u lam he) 0 v 0=0 := by
  rw [TernaryThetaZeroCoefficient.vectorPeriod_zero,mean_zero χ u lam he hc hlam]

end DirichletWeylBound.ActualThetaZeroMean
