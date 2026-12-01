module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCoreCompactMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierBroadCompactSpectrumErrors
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinSpectrumFourthMassAdd
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadUniformLogProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSelectedRadiusBudget
public import LeanEval.DirichletWeyl.WeylBoundDraft.PhysicalSpectrumBothErrors

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierBroadPairSpectrumErrors
open AdmissibleShortTransverseGeometry GaussianTransverseChart

open CarrierBroadCompactSpectrumErrors

lemma continuous_spectrum {q : ℕ} (χ : DirichletCharacter ℂ q) (N : Fin 4 → ℕ)
    (k : PhysicalProfileDyadic.Index 4) (j l m : ℕ) {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (d D σ T Δ b u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ)
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T) (ρ : Fin 4 → ℝ) :
    Continuous (fun t => CompactLogMellin.transform
      (logRemainder χ N k j l m ψ d D σ T Δ b u r₁ r₂ x a) (ProductMellin.verticalLine ρ t)) := by
  have hκ : ContDiff ℝ ∞ (fun v => ψ v*(1-CarrierCorePartition.core d D (v/(T/Real.exp u)))) :=
    hψ.mul (contDiff_const.sub ((CarrierCorePartition.smooth_core d D).comp (by fun_prop)))
  exact CarrierTransverseRapidMass.continuous_spectrum
    (CarrierTransverseRawJets.contDiff_original χ j l m (BroadUniformLogProfile.family.smooth (N,k))
      hκ hψc.mul_right hΔ hDT hb σ u r₁ r₂ x a)
    (CarrierTransverseRawJets.compact_original χ j l m (BroadUniformLogProfile.family.compact_value (N,k))
      _ σ T Δ b u r₁ r₂ x a) ρ

/-- Both actual compact-remainder spectral errors for the sum of the two original
carriers. No linearity of a potentially nonintegrable spectral functional is assumed. -/
theorem exists_bound {Ap : ℝ} (hAp : 2≤Ap) (hprime : PrimeFieldCharacterSumBound Ap)
    (c : ℝ) (hc : 0<c)
    {α β θ d D δout : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ)
    (hd : 0<d) (hdsmall : 64*Real.pi*d≤1)
    (hdlow : 2*CarrierSlopeBounds.upper β*d≤1) (hD : 1≤D)
    (hDhigh : 4≤CarrierSlopeBounds.lower α*D) (hδout : δout≤1/4) (M : ℝ)
    {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hs : Function.support ψ⊆Icc (-δout) δout)
    {B : ℝ} (hB : 0≤B) :
    ∃C : ℝ,0<C ∧ ∀N : Fin 4 → ℕ,∀k : PhysicalProfileDyadic.Index 4,
    ∀{q : ℕ}[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀T Δ σ b u r₁ r₂ x : ℝ,∀a : Fin 3 → ℝ,
    1≤T → 1≤Δ → Δ^2≤T → T/(32*Real.pi)≤Real.exp u →
    ((q:ℝ)*T)^θ≤T^2/Real.exp u → |x|≤B*((q:ℝ)*T)^2 → σ^2=1 → |b|=T →
    (∀z∈tsupport (BroadUniformLogProfile.family.value (N,k)),0≤u+z 3 ∧
      α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u ∧ scaled a z∈S) →
    ∀L : Fin 4 → ℝ,(∀i,0<L i) → ∀amp : ℂ,∀w : (ZMod q)ˣ,
    let R := fun t => CompactLogMellin.transform
      (logRemainder χ N k j l m ψ d D σ T Δ b u r₁ r₂ x a)
      (ProductMellin.verticalLine (fun _ => 1+c) t)+CompactLogMellin.transform
      (logRemainder χ N k j l m ψ d D σ T Δ (-b) u r₁ r₂ x a)
      (ProductMellin.verticalLine (fun _ => 1+c) t)
    ‖AnisotropicPrincipalProfile.error χ (MellinSpectrumFourthMass.scaled L amp (fun _ => 1+c) R) (fun _ => 1+c)‖+
      ‖AnisotropicProfileError.error χ w (MellinSpectrumFourthMass.scaled L amp (fun _ => 1+c) R) (fun _ => 1+c)‖≤
      C*(q:ℝ)^6*((∏i,L i^(1+c))*‖amp‖)*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*((q:ℝ)*T)^(-M) := by
  obtain ⟨Cr,hCr,hr⟩ := CarrierCoreCompactMass.exists_bound BroadUniformLogProfile.family
    hα hβ hθ hd hdlow hD hDhigh hδout M
    hS j l m ψ hψ hs (fun _ => 1+c) hB
  obtain ⟨Ce,hCe,he⟩ := PhysicalSpectrumBothErrors.exists_bound hAp hprime c hc
  refine ⟨Ce*(2*Cr),by positivity,?_⟩
  intro N k q iq hq χ hχ T Δ σ b u r₁ r₂ x a hT hΔ hDT hcenter hU hx hσ hbt hpar L hL amp w
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hR := CarrierSelectedRadiusBudget.small_radius (Real.exp_pos u) hd.le hdsmall hcenter
  obtain ⟨hi,hm⟩ := hr (N,k) χ ((q:ℝ)*T) T Δ σ b u r₁ r₂ x a
    (one_le_mul_of_one_le_of_one_le hq1 hT) hT (by nlinarith) hΔ
    hDT hR hU hx hσ hbt hpar
  have hbtm : |-b|=T := by simpa only [abs_neg] using hbt
  obtain ⟨him,hmm⟩ := hr (N,k) χ ((q:ℝ)*T) T Δ σ (-b) u r₁ r₂ x a
    (one_le_mul_of_one_le_of_one_le hq1 hT) hT (by nlinarith) hΔ
    hDT hR hU hx hσ hbtm hpar
  let Rp := fun t => CompactLogMellin.transform (logRemainder χ N k j l m ψ d D σ T Δ b u r₁ r₂ x a)
    (ProductMellin.verticalLine (fun _ => 1+c) t)
  let Rm := fun t => CompactLogMellin.transform (logRemainder χ N k j l m ψ d D σ T Δ (-b) u r₁ r₂ x a)
    (ProductMellin.verticalLine (fun _ => 1+c) t)
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hcp : AEStronglyMeasurable Rp :=  (continuous_spectrum χ N k j l m hψ hψc d D σ T Δ b u r₁ r₂ x a
    hΔ (by nlinarith) hbt.le (fun _ => 1+c)).aestronglyMeasurable
  have hcm : AEStronglyMeasurable Rm :=  (continuous_spectrum χ N k j l m hψ hψc d D σ T Δ (-b) u r₁ r₂ x a
    hΔ (by nlinarith) hbtm.le (fun _ => 1+c)).aestronglyMeasurable
  have his := MellinSpectrumFourthMassAdd.integrable (fun _ => 1+c) Rp Rm hcp hcm hi him
  have hms := (MellinSpectrumFourthMassAdd.mass_le (fun _ => 1+c) Rp Rm hcp hcm hi him).trans (add_le_add hm hmm)
  have herr := he q hq χ hχ w (fun _ => 1+c) (fun _ => le_rfl) L hL amp
    (fun t => Rp t+Rm t) his
  have hprod : 0≤∏i,L i^(1+c) := Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hL i).le _)
  exact (herr.trans (mul_le_mul_of_nonneg_left hms (by positivity))).trans_eq (by ring)

end DirichletWeylBound.CarrierBroadPairSpectrumErrors
