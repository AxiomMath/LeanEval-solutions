module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TransverseTransformRealWeight
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCappedFixedCoreFEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierCompactContourEnvelope
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierCoreScalarCutoff
open AdmissibleShortTransverseTransform

/-- The actual core F has one transverse-decay constant for every real part in a
fixed compact contour box, including all horizontal coordinate edges. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    {H : ℝ} (hH : 0<H)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {d D δ : ℝ} (hd : 0<d) (hdD : d≤D)
    {lo hi : ℝ} (hlo : 0<lo) (hhi : 0<hi)
    (hδ : δ≤1) (hψs : Function.support ψ⊆Icc (-δ) δ)
    (J : Set (Fin 4 → ℝ)) (hJ : IsCompact J)
    {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ρ∈J,∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (amp : ℂ),
    ∀σ T Δ b u r₁ r₂ : ℝ,∀a : Fin 3 → ℝ,
    0<T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → T/Real.exp u≤H → 1≤T^2/Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ scaled a z∈S) → ∀t : Space,∀y : ℝ,
    (1+‖t‖)^N*‖transform χ j l m (F.value p) (physical ψ d D (T/Real.exp u))
      (ResidualScalarCutoff.cutoff d (2*D) lo hi) amp
      (2*Real.pi*σ*(T^2/Real.exp u)) ((d*(T/Real.exp u))^2/Real.cosh 1^2)
      σ (-1) T Δ b u r₁ r₂ a (ProductMellin.verticalLine ρ t) y‖≤
      (C*‖amp‖*Δ^N*(Real.exp u)^(-3/2:ℝ)/T)/(1+|y|/(1+2*Real.pi*(T^2/Real.exp u)))^4 := by
  obtain ⟨C,hC,hb⟩ := CarrierCappedFixedCoreFEnvelope.exists_bound
    (UniformLogProfileCompactMultiplier.realWeight F J hJ) hH hψ hd hdD hlo hhi hδ hψs 0 hS N j l m
  refine ⟨C,hC,?_⟩
  intro p ρ hρ q χ amp σ T Δ b u r₁ r₂ a hT hΔ hDT hσ hbt hR hU hpar t y
  have hpar' : ∀z∈tsupport ((UniformLogProfileCompactMultiplier.realWeight F J hJ).value (p,⟨ρ,hρ⟩)),
      0≤u+z 3 ∧ scaled a z∈S := by
    rw [UniformLogProfileCompactMultiplier.realWeight_tsupport]
    exact hpar
  have hh := hb (p,⟨ρ,hρ⟩) χ amp σ T Δ b u r₁ r₂ a hT hΔ hDT hσ hbt hR hU hpar' t y
  rw [TransverseTransformRealWeight.transform] at hh
  exact hh

end DirichletWeylBound.CarrierCompactContourEnvelope
