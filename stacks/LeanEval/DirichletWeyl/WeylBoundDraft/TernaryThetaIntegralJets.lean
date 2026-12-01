module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaJetEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaCosetTauDifferential
public import Mathlib.Analysis.Calculus.ParametricIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaIntegralJets
open UpperHalfPlane Complex MeasureTheory Set Filter
open TernaryThetaDiscriminant TernaryThetaCosetTauRegularity TernaryThetaPrincipalDomain
open TernaryThetaDomainPairing EisensteinSpatialKernel
open scoped Topology

variable (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Continuous F) (r : Residues N)
  (hd : AllCuspDecay F)

def integrand (j k : ℕ) (p : Plane) (z : ℍ) : ℂ :=
  star (F z) * PlaneJetSeries.sumJet (jet N r z) j k p

def integralJet (j k : ℕ) (p : Plane) : ℂ :=
  ∫ z in domain N, integrand N F r j k p z

omit [NeZero N] in
include hF in
lemma measurable_integrand (j k : ℕ) (p : Plane) :
    Measurable (integrand N F r j k p) :=
  hF.star.measurable.mul (TernaryThetaJetEnvelope.measurable_sumJet N r j k p)

include hd hF in
lemma band_bound {δ : ℝ} (hδ : 0 < δ) (j k : ℕ) :
    ∃ B : ℍ → ℝ, Integrable B (volume.restrict (domain N)) ∧
      ∀ z : ℍ, ∀ p : Plane, δ ≤ p.2 → ‖integrand N F r j k p z‖ ≤ B z := by
  obtain ⟨C,hC,τ,hb⟩ := TernaryThetaJetEnvelope.sumJet_bound N r hδ j k
  refine ⟨fun z => C * ‖star (F z) * TernaryThetaCosetKernel.normalized N r z τ‖,
    (integrable_pairing N F hF r hd τ).norm.const_mul C,?_⟩
  intro z p hp
  dsimp only
  rw [integrand,norm_mul,norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb z p hp) (norm_nonneg _)

include hd hF in
lemma integrable_integrand (j k : ℕ) {p : Plane} (hp : 0 < p.2) :
    Integrable (integrand N F r j k p) (volume.restrict (domain N)) := by
  obtain ⟨B,hB,hb⟩ := band_bound N F hF r hd hp j k
  exact hB.mono' (measurable_integrand N F hF r j k p).aestronglyMeasurable
    (ae_of_all _ (fun z => hb z p le_rfl))

lemma hasFDerivAt_integrand (j k : ℕ) {p : Plane} (hp : 0 < p.2) (z : ℍ) :
    HasFDerivAt (fun p => integrand N F r j k p z)
      (gradient (integrand N F r (j+1) k p z) (integrand N F r j (k+1) p z)) p := by
  have h := (TernaryThetaCosetTauDifferential.sumJet_derivatives N r z j k p hp).const_mul (star (F z))
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [gradient_apply,integrand,smul_apply,smul_eq_mul]
  ring

lemma measurable_gradient {α : Type*} [MeasurableSpace α] {a b : α → ℂ}
    (ha : Measurable a) (hb : Measurable b) : Measurable (fun z => gradient (a z) (b z)) :=
  (((ContinuousLinearMap.smulRightL ℝ Plane ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.measurable.comp ha).add
    ((ContinuousLinearMap.smulRightL ℝ Plane ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.measurable.comp hb))

lemma integral_gradient {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α → ℂ}
    (ha : Integrable a μ) (hb : Integrable b μ) :
    (∫ z, gradient (a z) (b z) ∂μ) = gradient (∫ z, a z ∂μ) (∫ z, b z ∂μ) := by
  let L := ContinuousLinearMap.smulRightL ℝ Plane ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let M := ContinuousLinearMap.smulRightL ℝ Plane ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  change (∫ z, L (a z)+M (b z) ∂μ) = L (∫ z,a z ∂μ)+M (∫ z,b z ∂μ)
  rw [integral_add (L.integrable_comp ha) (M.integrable_comp hb),L.integral_comp_comm ha,M.integral_comp_comm hb]

include hd hF in
lemma hasFDerivAt_integralJet (j k : ℕ) {p : Plane} (hp : 0 < p.2) :
    HasFDerivAt (integralJet N F r j k)
      (gradient (integralJet N F r (j+1) k p) (integralJet N F r j (k+1) p)) p := by
  obtain ⟨B,hB,hb⟩ := band_bound N F hF r hd (half_pos hp) (j+1) k
  obtain ⟨C,hC,hc⟩ := band_bound N F hF r hd (half_pos hp) j (k+1)
  have hs : {x : Plane | p.2/2 < x.2} ∈ nhds p :=
    continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z => integrand N F r j k x z)
    (F' := fun x z => gradient (integrand N F r (j+1) k x z) (integrand N F r j (k+1) x z)) hs
    (Eventually.of_forall (fun x => (measurable_integrand N F hF r j k x).aestronglyMeasurable))
    (integrable_integrand N F hF r hd j k hp)
    (measurable_gradient (measurable_integrand N F hF r (j+1) k p)
      (measurable_integrand N F hF r j (k+1) p)).aestronglyMeasurable
    (ae_of_all _ (fun z x hx => (PlaneJetSeries.norm_gradient_le _ _).trans
      (add_le_add (hb z x hx.le) (hc z x hx.le)))) (hB.add hC)
    (ae_of_all _ (fun z x hx => hasFDerivAt_integrand N F r j k ((half_pos hp).trans hx) z))
  rw [integral_gradient (integrable_integrand N F hF r hd (j+1) k hp)
    (integrable_integrand N F hF r hd j (k+1) hp)] at hh
  exact hh

end DirichletWeylBound.TernaryThetaIntegralJets
