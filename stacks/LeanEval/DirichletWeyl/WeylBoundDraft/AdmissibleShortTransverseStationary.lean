module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseVariation
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLocalizedIntegralJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.VectorCoshAnnulusReal

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseStationary
open AdmissibleShortTransverseGeometry GaussianTransverseChart
open AdmissibleShortTransverseVariation

/-- All actual transverse derivatives pass through the v integral as genuine
operator-valued oscillatory amplitudes. -/
lemma jet_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (N j l m : ℕ)
    {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (σ u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    iteratedFDeriv ℝ N (AdmissibleShortLocalizedIntegralJets.integrated χ j l m G κ c σ s T Δ b u r₁ r₂ y a) z=
      ∫v : ℝ,CoshMellinSmoothCutoff.phase c b y v •
        (κ v • amplitude χ N j l m G σ s T Δ b u r₁ r₂ a z v) := by
  have hJ := AdmissibleShortLocalizedIntegralJets.contDiff_joint χ j l m hG hκ hc hs hΔ hDT hb σ u r₁ r₂ y a
  change iteratedFDeriv ℝ N (fun z => ∫v : ℝ,
    AdmissibleShortLocalizedIntegralJets.joint χ j l m G κ c σ s T Δ b u r₁ r₂ y a (z,v)) z=_
  rw [CompactIntegralJet.jet_eq volume hJ hGc hκc
      (AdmissibleShortLocalizedIntegralJets.joint_zero χ j l m G κ c σ s T Δ b u r₁ r₂ y a)]
  apply integral_congr_ae
  filter_upwards [] with v
  have hf : ContDiff ℝ ∞ (fun z => AdmissibleShortLocalizedJointJets.localized χ j l m G σ s T Δ b u r₁ r₂ a (z,v)) :=
    (contDiff_localized χ j l m hG hs hΔ hDT hb σ u r₁ r₂ a).comp (contDiff_id.prodMk contDiff_const)
  have he := iteratedFDeriv_const_smul_apply' (x := z)
    (f := fun z => AdmissibleShortLocalizedJointJets.localized χ j l m G σ s T Δ b u r₁ r₂ a (z,v))
    (a := κ v*CoshMellinSmoothCutoff.phase c b y v)
    (hf.contDiffAt.of_le (by simp : (N:ℕ∞ω)≤∞))
  change iteratedFDeriv ℝ N (fun z => AdmissibleShortLocalizedIntegralJets.joint χ j l m G κ c σ s T Δ b u r₁ r₂ y a (z,v)) z=_ at he
  rw [he,mul_smul,smul_comm]
  rfl

/-- The exact integral jet obeys the annular bound for its actual amplitude. -/
lemma norm_jet_le {q : ℕ} (χ : DirichletCharacter ℂ q) (N j l m : ℕ)
    {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    {c s T Δ b y r R M V : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hbt : |b|≤T)
    (σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z : Space)
    (hy : y≠0) (hr : 0<r) (hrR : r<R) (hR1 : R≤1)
    (hann : Function.support κ ⊆ Icc (-R) (-r) ∪ Icc r R)
    (hclip : ∀v∈tsupport κ,c≤CoshResidualPhase.shape v) (hM : 0≤M) (hV : 0≤V)
    (hb : ∀v,‖κ v • amplitude χ N j l m G σ s T Δ b u r₁ r₂ a z v‖≤M)
    (hi : Integrable (deriv (fun v => κ v • amplitude χ N j l m G σ s T Δ b u r₁ r₂ a z v)))
    (hv : (∫v : ℝ,‖deriv (fun v => κ v • amplitude χ N j l m G σ s T Δ b u r₁ r₂ a z v) v‖)≤V) :
    ‖iteratedFDeriv ℝ N (AdmissibleShortLocalizedIntegralJets.integrated χ j l m G κ c σ s T Δ b u r₁ r₂ y a) z‖≤
      16*Real.cosh 1*(M+V)*R/Real.sqrt |y| := by
  have hf := contDiff_amplitude χ N j l m hG hs hΔ hDT hbt σ u r₁ r₂ a z
  rw [jet_eq χ N j l m hG hGc hκ hκc hc hs hΔ hDT hbt σ u r₁ r₂ y a z]
  exact VectorCoshAnnulusReal.cutoff_bound hc hy hr hrR hR1 (hf.of_le (by simp))
    (hκ.of_le (by simp)) hκc hi hclip hann hM hb hV hv

/-- The true retained annulus gains R/sqrt(abs y) in every transverse jet.
All physical amplitude suprema and variations are proved from actual Gaussian jets. -/
theorem exists_bound {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
    ∀ B V : ℝ,0≤B → 0≤V → (∀v,‖κ v‖≤B) → Integrable (deriv κ) →
      (∫v : ℝ,‖deriv κ v‖)≤V →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (c σ s T Δ b u r₁ r₂ y r R : ℝ) (a : Fin 3 → ℝ),
      0<c → y≠0 → 0<r → r<R → R≤1 → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      tsupport κ ⊆ Icc v₀ v₁ → Function.support κ ⊆ Icc (-R) (-r) ∪ Icc r R →
      (∀v∈tsupport κ,c≤CoshResidualPhase.shape v) →
      (∀z∈tsupport G,0≤u+z 3 ∧ scaled a z∈A) → ∀z : Space,
      ‖iteratedFDeriv ℝ N (AdmissibleShortLocalizedIntegralJets.integrated χ j l m G κ c σ s T Δ b u r₁ r₂ y a) z‖ ≤
        C*(B*(1+ScaledVariationTransfer.kernelMass)+V)*Δ^N*(Real.exp u)^(-3/2 : ℝ)*R/Real.sqrt |y| := by
  obtain ⟨C,hC,hbound⟩ := AdmissibleShortTransverseVariation.exists_bound hG hGc v₀ v₁ hA N j l m
  refine ⟨16*Real.cosh 1*C,by positivity,?_⟩
  intro κ hκ hκc B V hB hV hκb hiκ hvar q χ c σ s T Δ b u r₁ r₂ y r R a hc hy hr hrR hR1 hσ hs hΔ hDT hbt hκs hann hclip hpar z
  obtain ⟨hb,hi,hv⟩ := hbound κ (hκ.of_le (by simp)) B V hB hκb hiκ hvar χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt hκs hpar z
  have hM : 0≤B*(C*Δ^N*(Real.exp u)^(-3/2 : ℝ)) := by positivity
  have hV' : 0≤(C*Δ^N*(Real.exp u)^(-3/2 : ℝ))*(B*ScaledVariationTransfer.kernelMass+V) := by
    have := ScaledVariationTransfer.kernelMass_nonneg
    positivity
  have hh := norm_jet_le χ N j l m hG hGc hκ hκc hc hs hΔ (by nlinarith) hbt.le
    σ u r₁ r₂ a z hy hr hrR hR1 hann hclip hM hV' hb hi hv
  exact hh.trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortTransverseStationary
