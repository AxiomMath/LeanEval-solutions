module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCappedCoreFJointMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadUniformLogProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierCappedBroadCoreF
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierCoreScalarCutoff
open AdmissibleShortTransverseTransform

/-- Literal broad-cutoff/dyadic consumer, with its constant before both family indices. -/
theorem exists_envelope
    {H : ℝ} (hH : 0<H)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    {lo hi : ℝ} (hlo : 0<lo) (hhi : 0<hi)
    (hδ : δ≤1) (hψs : Function.support ψ⊆Icc (-δ) δ)
    (ρ : Fin 4 → ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀n : Fin 4 → ℕ,∀k : PhysicalProfileDyadic.Index 4,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ),
    ∀σ T Δ b u r₁ r₂ : ℝ,∀a : Fin 3 → ℝ,
    0<T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → T/Real.exp u≤H → 1≤T^2/Real.exp u →
    (∀z∈tsupport (fun z => ((PhysicalProfileDyadic.weight k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)*BroadFourCutoff.value n (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)),0≤u+z 3 ∧ scaled a z∈S) → ∀t : Space,∀y : ℝ,
    (1+‖t‖)^N*‖transform χ j l m (fun z => ((PhysicalProfileDyadic.weight k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)*BroadFourCutoff.value n (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)) (physical ψ d D (T/Real.exp u)) (ResidualScalarCutoff.cutoff d (2*D) lo hi) amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖≤
      (C*‖amp‖*Δ^N*(Real.exp u)^(-3/2:ℝ)/T)/(1+|y|/(1+2*Real.pi*(T^2/Real.exp u)))^4 := by
  obtain ⟨C,hC,hb⟩ := CarrierCappedFixedCoreFEnvelope.exists_bound BroadUniformLogProfile.family
    hH hψ hd hdD hlo hhi hδ hψs ρ hS N j l m
  refine ⟨C,hC,?_⟩
  intro n k q χ
  have he := funext (BroadUniformLogProfile.value_eq n k)
  simpa only [he] using hb (n,k) χ

/-- Literal broad-cutoff/dyadic consumer, with its constant before both family indices. -/
theorem exists_mass
    {H : ℝ} (hH : 0<H)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    {lo hi : ℝ} (hlo : 0<lo) (hhi : 0<hi)
    (hδ : δ≤1) (hψs : Function.support ψ⊆Icc (-δ) δ)
    (ρ : Fin 4 → ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀n : Fin 4 → ℕ,∀k : PhysicalProfileDyadic.Index 4,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ),
    ∀σ T Δ b u r₁ r₂ : ℝ,∀a : Fin 3 → ℝ,
    0<T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → T/Real.exp u≤H → 1≤T^2/Real.exp u →
    (∀z∈tsupport (fun z => ((PhysicalProfileDyadic.weight k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)*BroadFourCutoff.value n (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)),0≤u+z 3 ∧ scaled a z∈S) → ∀y : ℝ,
    Integrable (fun t : Space => (1+‖ProductMellin.verticalLine ρ t‖)^4*‖transform χ j l m (fun z => ((PhysicalProfileDyadic.weight k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)*BroadFourCutoff.value n (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)) (physical ψ d D (T/Real.exp u)) (ResidualScalarCutoff.cutoff d (2*D) lo hi) amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*‖transform χ j l m (fun z => ((PhysicalProfileDyadic.weight k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)*BroadFourCutoff.value n (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)) (physical ψ d D (T/Real.exp u)) (ResidualScalarCutoff.cutoff d (2*D) lo hi) amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖)≤
      (C*‖amp‖*Δ^9*(Real.exp u)^(-3/2:ℝ)/T)/(1+|y|/(1+2*Real.pi*(T^2/Real.exp u)))^4 := by
  obtain ⟨C,hC,hb⟩ := CarrierCappedCoreFMass.exists_bound BroadUniformLogProfile.family
    hH hψ hd hdD hlo hhi hδ hψs ρ hS j l m
  refine ⟨C,hC,?_⟩
  intro n k q χ
  have he := funext (BroadUniformLogProfile.value_eq n k)
  simpa only [he] using hb (n,k) χ

/-- Literal broad-cutoff/dyadic consumer, with its constant before both family indices. -/
theorem exists_joint_mass
    {H : ℝ} (hH : 0<H)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    {lo hi : ℝ} (hlo : 0<lo) (hhi : 0<hi)
    (hδ : δ≤1) (hψs : Function.support ψ⊆Icc (-δ) δ)
    (ρ : Fin 4 → ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀n : Fin 4 → ℕ,∀k : PhysicalProfileDyadic.Index 4,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ),
    ∀σ T Δ b u r₁ r₂ : ℝ,∀a : Fin 3 → ℝ,
    0<T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → T/Real.exp u≤H → 1≤T^2/Real.exp u →
    (∀z∈tsupport (fun z => ((PhysicalProfileDyadic.weight k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)*BroadFourCutoff.value n (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)),0≤u+z 3 ∧ scaled a z∈S) →
    let G : Space×ℝ → ℂ := fun w => transform χ j l m (fun z => ((PhysicalProfileDyadic.weight k (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z)*BroadFourCutoff.value n (BroadLogCutoffFamily.point (PhysicalProfileDyadic.scales k) z):ℝ):ℂ)) (physical ψ d D (T/Real.exp u)) (ResidualScalarCutoff.cutoff d (2*D) lo hi) amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ w.1) w.2
    Continuous G ∧ Integrable G ∧
    Integrable (fun p : Space×ℝ => (1+‖ProductMellin.verticalLine ρ p.1‖)^4*‖G p‖) ∧
    (∫p : Space×ℝ,(1+‖ProductMellin.verticalLine ρ p.1‖)^4*‖G p‖)≤
      C*‖amp‖*Δ^9*(Real.exp u)^(-3/2:ℝ)*(T^2/Real.exp u)/T := by
  obtain ⟨C,hC,hb⟩ := CarrierCappedCoreFJointMass.exists_bound BroadUniformLogProfile.family
    hH hψ hd hdD hlo hhi hδ hψs ρ hS j l m
  refine ⟨C,hC,?_⟩
  intro n k q χ
  have he := funext (BroadUniformLogProfile.value_eq n k)
  simpa only [he] using hb (n,k) χ

end DirichletWeylBound.CarrierCappedBroadCoreF
