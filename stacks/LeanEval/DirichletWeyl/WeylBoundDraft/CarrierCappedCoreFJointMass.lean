module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCappedCoreFMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierJointFMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierFJointContinuity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierCappedCoreFJointMass
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierCoreScalarCutoff
open AdmissibleShortTransverseTransform

/-- The genuine physical-core F is jointly continuous and integrable. Its full scalar
frequency integral costs U, in addition to the sharp fixed-frequency factor 1/T. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    {H : ℝ} (hH : 0<H)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    {lo hi : ℝ} (hlo : 0<lo) (hhi : 0<hi)
    (hδ : δ≤1) (hψs : Function.support ψ⊆Icc (-δ) δ)
    (ρ : Fin 4 → ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ),
    ∀σ T Δ b u r₁ r₂ : ℝ,∀a : Fin 3 → ℝ,
    0<T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → T/Real.exp u≤H → 1≤T^2/Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈S) →
    let G : Space×ℝ → ℂ := fun w => transform χ j l m (F.value p) (physical ψ d D (T/Real.exp u)) (ResidualScalarCutoff.cutoff d (2*D) lo hi) amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ w.1) w.2
    Continuous G ∧ Integrable G ∧
    Integrable (fun p : Space×ℝ => (1+‖ProductMellin.verticalLine ρ p.1‖)^4*‖G p‖) ∧
    (∫p : Space×ℝ,(1+‖ProductMellin.verticalLine ρ p.1‖)^4*‖G p‖)≤
      C*‖amp‖*Δ^9*(Real.exp u)^(-3/2:ℝ)*(T^2/Real.exp u)/T := by
  obtain ⟨Ce,hCe,he⟩ := CarrierCappedFixedCoreFEnvelope.exists_bound F hH hψ hd hdD hlo hhi hδ hψs ρ hS 9 j l m
  obtain ⟨Cm,hCm,hm⟩ := CarrierJointFMass.exists_bound ρ
  refine ⟨Cm*Ce*(1+2*Real.pi),by positivity,?_⟩
  intro p q χ amp σ T Δ b u r₁ r₂ a hT hΔ hDT hσ hbt hR hU hpar
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs
  have hk := smooth hψ d D (T/Real.exp u)
  have hkc : HasCompactSupport (physical ψ d D (T/Real.exp u)) := hψc.mul_right
  obtain ⟨a₀,a₁,ha,hηs⟩ := CarrierFixedCoreFEnvelope.log_support hd (hd.trans_le hdD) hlo hhi
  have hc := CarrierFJointContinuity.continuous_transform χ j l m (F.smooth p) (F.compact_value p)
    hk hkc (ResidualScalarCutoff.contDiff d (2*D) lo hi) hηs
    (by positivity : 0<(d*(T/Real.exp u))^2/Real.cosh 1^2)
    (by norm_num : (-1:ℝ)^2=1) hΔ (by nlinarith : Δ≤T) hbt.le amp
    (2*Real.pi*σ*(T^2/Real.exp u)) σ u r₁ r₂ a ρ
  obtain ⟨hint,hb⟩ := hm _ hc (Ce*‖amp‖*Δ^9*(Real.exp u)^(-3/2:ℝ)/T)
    (1+2*Real.pi*(T^2/Real.exp u)) (by positivity) (by positivity)
    (fun t y => he p χ amp σ T Δ b u r₁ r₂ a hT hΔ hDT hσ hbt hR hU hpar t y)
  have hif := hint.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (fun z => by
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg (ProductMellin.verticalLine ρ z.1)]))))
  refine ⟨hc,hif,hint,hb.trans ?_⟩
  have hw : 1+2*Real.pi*(T^2/Real.exp u)≤(1+2*Real.pi)*(T^2/Real.exp u) := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hw (show 0≤Cm*(Ce*‖amp‖*Δ^9*(Real.exp u)^(-3/2:ℝ)/T) by positivity)
  exact hh.trans_eq (by ring)

end DirichletWeylBound.CarrierCappedCoreFJointMass
