module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCoreFCapScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCoreFScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCoreScalarCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCoreVariation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortUniformGlobalEnvelopeCap

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierCappedCoreFEnvelope
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierCoreScalarCutoff
open AdmissibleShortTransverseTransform

/-- True fixed-cap physical-core F envelope, uniform over the genuine compact logarithmic family.
The scalar cutoff and amplitude remain explicit and the Delta loss is retained. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) {u₀ u₁ : ℝ} (hu : u₀<u₁)
    (hηs : Function.support η⊆Icc (Real.exp u₀) (Real.exp u₁))
    {H : ℝ} (_hH : 0<H)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    (hδ : δ≤1) (hψs : Function.support ψ⊆Icc (-δ) δ)
    (ρ : Fin 4 → ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ),
    ∀σ T Δ b u r₁ r₂ : ℝ,∀a : Fin 3 → ℝ,
    0<T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → T/Real.exp u≤H → 1≤T^2/Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈S) → ∀t : Space,∀y : ℝ,
    (1+‖t‖)^N*‖transform χ j l m (F.value p) (physical ψ d D (T/Real.exp u)) η amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖≤
      (C*‖amp‖*Δ^N*(Real.exp u)^(-3/2:ℝ)/T)/(1+|y|/(1+2*Real.pi*(T^2/Real.exp u)))^4 := by
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs
  obtain ⟨L₀,hL₀⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  obtain ⟨L,hL⟩ : ∃ L : ℝ, 0≤L ∧ ∀ v, ‖ψ v‖≤L :=
    ⟨max L₀ 0,le_max_right _ _,fun v => (hL₀ v).trans (le_max_left _ _)⟩
  obtain ⟨hL,hψb⟩ := hL
  let V : ℝ := 2*(∫v : ℝ,‖deriv ψ v‖)+2*L*(∫v : ℝ,‖deriv CarrierDyadicPartition.cutoff v‖)
  have hV : 0≤V := by dsimp [V];positivity
  let B : ℝ := 2*L*(1+ScaledVariationTransfer.kernelMass)+V
  have hkm := ScaledVariationTransfer.kernelMass_nonneg
  have hB : 0≤B := by dsimp [B];positivity
  have hD : 0<D := hd.trans_le hdD
  obtain ⟨C,hC,hbound⟩ := AdmissibleShortUniformGlobalEnvelopeCap.exists_bound F hη hu hηs
    ρ (-δ) δ (2*D*H) hS N j l m
  refine ⟨2*D*C*(B+1),by positivity,?_⟩
  intro p q χ amp σ T Δ b u r₁ r₂ a hT hΔ hDT hσ hbt hR hU hpar t y
  have hR0 : 0<T/Real.exp u := by positivity
  have hk := smooth hψ d D (T/Real.exp u)
  have hkc : HasCompactSupport (physical ψ d D (T/Real.exp u)) := hψc.mul_right
  obtain ⟨hvi,hvb⟩ := CarrierCoreVariation.variation_physical_core hψ hψc hL hψb hd hD hR0
  have hi : Integrable (deriv (physical ψ d D (T/Real.exp u))) :=
    (integrable_norm_iff (hk.continuous_deriv (by simp)).aestronglyMeasurable).mp hvi
  have hsupp := tsupport_bounds hd hdD hR0 hψs
  have hann : Function.support (physical ψ d D (T/Real.exp u))⊆
      Icc (-(2*D*(T/Real.exp u))) (-(d*(T/Real.exp u))) ∪ Icc (d*(T/Real.exp u)) (2*D*(T/Real.exp u)) := by
    intro v hv
    obtain ⟨hl,hu,_⟩ := hsupp (subset_closure hv)
    rcases le_total v 0 with hn|hp
    · left;rw [abs_of_nonpos hn] at hl hu;constructor <;> linarith
    · right;rw [abs_of_nonneg hp] at hl hu;exact ⟨hl,hu⟩
  have h := hbound p _ hk hkc (2*L) V (by positivity) hV
    (CarrierCoreVariation.norm_physical_core hL hψb d D (T/Real.exp u)) hi hvb χ amp
    (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
    σ (-1) T Δ b u r₁ r₂ (d*(T/Real.exp u)) (2*D*(T/Real.exp u)) a
    (CarrierCoreFScale.phase_ge hσ hU) (by positivity) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right hdD hR0.le])
    (CarrierCoreFCapScale.outer_radius_le hD.le hR) hσ (by norm_num) hΔ hDT hbt
    (fun v hv => abs_le.mp (hsupp hv).2.2) hann (fun v hv => clip hd hdD hR0 hδ hψs hv) hpar t y
  rw [CarrierCoreFScale.phase_norm hσ (by positivity)] at h
  apply h.trans
  have hc := CarrierCoreFScale.radius_scale hT (Real.exp_pos u) hD.le hσ
  rw [CarrierCoreFScale.phase_norm hσ (by positivity)] at hc
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = (C*‖amp‖*B*Δ^N*(Real.exp u)^(-3/2:ℝ))*
        ((2*D*(T/Real.exp u))/(1+2*Real.pi*(T^2/Real.exp u))) := by dsimp [B];ring
    _ ≤ (C*‖amp‖*B*Δ^N*(Real.exp u)^(-3/2:ℝ))*(2*D/T) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (show B≤B+1 by linarith)
        (show 0≤2*D*C*‖amp‖*Δ^N*(Real.exp u)^(-3/2:ℝ)/T by positivity)
      exact (le_of_eq (by ring)).trans (hh.trans (le_of_eq (by ring)))

end DirichletWeylBound.CarrierCappedCoreFEnvelope
