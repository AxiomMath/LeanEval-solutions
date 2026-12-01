module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaHalfJetEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaIntegralJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaHalfIntegralJets
open UpperHalfPlane Complex MeasureTheory Set Filter
open TernaryThetaRectangularTauJets TernaryThetaPrincipalDomain
open TernaryThetaIntegralJets (measurable_gradient integral_gradient)
open TernaryThetaDomainPairing EisensteinSpatialKernel
open scoped Topology

open TernaryThetaRectangularDiscriminant TernaryThetaSelectedDilation

variable (odd : Bool) (D M R : ℕ) [NeZero D] [NeZero M] [NeZero R] (r : Residues M R) (F : ℍ → ℂ) (hF : Continuous F)
  (hd : AllCuspDecay F)

def integrand (j k : ℕ) (p : Plane) (z : ℍ) : ℂ :=
  star (F z) * PlaneJetSeries.sumJet (jet odd M R r (halfSource z)) j k p

def integralJet (j k : ℕ) (p : Plane) : ℂ :=
  ∫ z in domain D, integrand odd M R r F j k p z

omit [NeZero M] [NeZero R] in
include hF in
lemma measurable_integrand (j k : ℕ) (p : Plane) :
    Measurable (integrand odd M R r F j k p) :=
  hF.star.measurable.mul (TernaryThetaHalfJetEnvelope.measurable_sumJet odd M R r j k p)

include hd hF in
lemma band_bound {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) :
    ∃ B : ℍ → ℝ, Integrable B (volume.restrict (domain D)) ∧
      ∀ z : ℍ, ∀ p : Plane, δ ≤ p.2 → ‖integrand odd M R r F j k p z‖ ≤ B z := by
  obtain ⟨C,hC,τ,hb⟩ := TernaryThetaHalfJetEnvelope.sumJet_bound odd M R r hδ j k
  refine ⟨fun z => C * ‖star (F z) * TernaryThetaHalfComponentIntegrability.evenKernel M R r z τ‖,
    (TernaryThetaHalfComponentIntegrability.integrable_even D M R F hF hd r τ).norm.const_mul C,?_⟩
  intro z p hp
  dsimp only
  rw [integrand,norm_mul,norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb z p hp) (norm_nonneg _)

include hd hF in
lemma integrable_integrand (j k : ℕ) {p : Plane} (hp : 0 < p.2) :
    Integrable (integrand odd M R r F j k p) (volume.restrict (domain D)) := by
  obtain ⟨B,hB,hb⟩ := band_bound odd D M R r F hF hd hp j k
  exact hB.mono' (measurable_integrand odd M R r F hF j k p).aestronglyMeasurable
    (ae_of_all _ (fun z => hb z p le_rfl))

lemma hasFDerivAt_integrand (j k : ℕ) {p : Plane} (hp : 0 < p.2) (z : ℍ) :
    HasFDerivAt (fun p => integrand odd M R r F j k p z)
      (gradient (integrand odd M R r F (j+1) k p z) (integrand odd M R r F j (k+1) p z)) p := by
  have h := (TernaryThetaRectangularTauJets.sumJet_derivatives odd M R r (halfSource z) j k p hp).const_mul (star (F z))
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [gradient_apply,integrand,smul_apply,smul_eq_mul]
  ring

include hd hF in
lemma hasFDerivAt_integralJet (j k : ℕ) {p : Plane} (hp : 0 < p.2) :
    HasFDerivAt (integralJet odd D M R r F j k)
      (gradient (integralJet odd D M R r F (j+1) k p) (integralJet odd D M R r F j (k+1) p)) p := by
  obtain ⟨B,hB,hb⟩ := band_bound odd D M R r F hF hd (half_pos hp) (j+1) k
  obtain ⟨C,hC,hc⟩ := band_bound odd D M R r F hF hd (half_pos hp) j (k+1)
  have hs : {x : Plane | p.2/2 < x.2} ∈ nhds p :=
    continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z => integrand odd M R r F j k x z)
    (F' := fun x z => gradient (integrand odd M R r F (j+1) k x z) (integrand odd M R r F j (k+1) x z)) hs
    (Eventually.of_forall (fun x => (measurable_integrand odd M R r F hF j k x).aestronglyMeasurable))
    (integrable_integrand odd D M R r F hF hd j k hp)
    (measurable_gradient (measurable_integrand odd M R r F hF (j+1) k p)
      (measurable_integrand odd M R r F hF j (k+1) p)).aestronglyMeasurable
    (ae_of_all _ (fun z x hx => (PlaneJetSeries.norm_gradient_le _ _).trans
      (add_le_add (hb z x hx.le) (hc z x hx.le)))) (hB.add hC)
    (ae_of_all _ (fun z x hx => hasFDerivAt_integrand odd M R r F j k ((half_pos hp).trans hx) z))
  rw [integral_gradient (integrable_integrand odd D M R r F hF hd (j+1) k hp)
    (integrable_integrand odd D M R r F hF hd j (k+1) hp)] at hh
  exact hh

end DirichletWeylBound.TernaryThetaHalfIntegralJets
