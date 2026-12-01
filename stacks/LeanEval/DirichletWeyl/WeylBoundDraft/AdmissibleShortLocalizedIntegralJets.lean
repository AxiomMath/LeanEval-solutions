module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLocalizedTransverseJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactIntegralJet
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshMellinSmoothCutoff

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortLocalizedIntegralJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart

def joint {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (G : Space → ℂ) (κ : ℝ → ℂ)
    (c σ s T Δ b u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ) (p : Space×ℝ) : ℂ :=
  (κ p.2*CoshMellinSmoothCutoff.phase c b y p.2)*
    AdmissibleShortLocalizedTransverseJets.localized χ j l m G σ s T Δ b u r₁ r₂ a p.2 p.1

def integrated {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (G : Space → ℂ) (κ : ℝ → ℂ)
    (c σ s T Δ b u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ) (z : Space) : ℂ :=
  ∫v : ℝ,joint χ j l m G κ c σ s T Δ b u r₁ r₂ y a (z,v)

lemma contDiff_joint {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) {κ : ℝ → ℂ} (hκ : ContDiff ℝ ∞ κ)
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1≤Δ) (hDT : Δ≤T) (hb : |b|≤T)
    (σ u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (joint χ j l m G κ c σ s T Δ b u r₁ r₂ y a) := by
  have hp := (AdmissibleShortFullLogGaussianPhysical.contDiff_physical χ j l m σ hs hΔ hDT hb).comp
    (contDiff_coordinates u r₁ r₂ a)
  have hf := (CoshMellinSmoothCutoff.contDiff_joint_phase hc b).comp ((contDiff_const (c := y)).prodMk (contDiff_snd : ContDiff ℝ ∞ (fun p : Space×ℝ => p.2)))
  exact ((hκ.comp contDiff_snd).mul hf).mul ((hG.comp contDiff_fst).mul hp)

lemma joint_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (G : Space → ℂ) (κ : ℝ → ℂ)
    (c σ s T Δ b u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ) (p : Space×ℝ)
    (hp : p∉tsupport G×ˢtsupport κ) : joint χ j l m G κ c σ s T Δ b u r₁ r₂ y a p=0 := by
  by_cases hz : p.1∈tsupport G
  · have hv : p.2∉tsupport κ := fun hv => hp ⟨hz,hv⟩
    simp [joint,image_eq_zero_of_notMem_tsupport hv]
  · simp [joint,AdmissibleShortLocalizedTransverseJets.localized,image_eq_zero_of_notMem_tsupport hz]

/-- Actual localized v integration preserves every transverse Gaussian jet with the true
L1 mass of the physical cutoff. The constant is independent of the Mellin frequency y. -/
theorem exists_bound {G : Space → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀κ : ℝ → ℂ,ContDiff ℝ ∞ κ → HasCompactSupport κ →
      Function.support κ ⊆ Icc v₀ v₁ →
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (c σ s T Δ b u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ),
      0<c → σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T →
      (∀z∈tsupport G,0≤u+z 3 ∧ scaled a z∈A) → ∀z : Space,
      ‖iteratedFDeriv ℝ N (integrated χ j l m G κ c σ s T Δ b u r₁ r₂ y a) z‖ ≤
        C*Δ^N*(Real.exp u)^(-3/2 : ℝ)*(∫v : ℝ,‖κ v‖) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortLocalizedTransverseJets.exists_bound hG hGc v₀ v₁ hA 0 N j l m
  refine ⟨C,hC,?_⟩
  intro κ hκ hκc hκs q χ c σ s T Δ b u r₁ r₂ y a hc hσ hs hΔ hDT hbt hpar z
  have hDT' : Δ≤T := by nlinarith
  have hJ := contDiff_joint χ j l m hG hκ hc hs hΔ hDT' hbt.le σ u r₁ r₂ y a
  have hmajor := ((hκ.continuous.integrable_of_hasCompactSupport (μ := volume) hκc).norm).const_mul
    (C*Δ^N*(Real.exp u)^(-3/2 : ℝ))
  have hh := CompactIntegralJet.norm_le (volume : Measure ℝ) hJ hGc hκc
    (joint_zero χ j l m G κ c σ s T Δ b u r₁ r₂ y a) N z hmajor (fun v => by
      have hf := hG.mul (AdmissibleShortTransversePhysicalJets.contDiff_body χ j l m σ hs hΔ hDT'
        hbt.le u r₁ r₂ a v)
      have he := iteratedFDeriv_const_smul_apply' (x := z)
        (f := AdmissibleShortLocalizedTransverseJets.localized χ j l m G σ s T Δ b u r₁ r₂ a v)
        (a := κ v*CoshMellinSmoothCutoff.phase c b y v)
        (hf.contDiffAt.of_le (by simp : (N:ℕ∞ω)≤∞))
      change iteratedFDeriv ℝ N (fun z => joint χ j l m G κ c σ s T Δ b u r₁ r₂ y a (z,v)) z=_ at he
      rw [he,norm_smul,norm_mul,CoshMellinSmoothCutoff.norm_phase,mul_one]
      by_cases hv : κ v=0
      · simp [hv]
      · have h := hb χ σ s T Δ b u r₁ r₂ v a hσ hs hΔ hDT hbt (hκs hv) hpar z
        simp only [pow_zero,div_one] at h
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left h (norm_nonneg (κ v)))
  change ‖iteratedFDeriv ℝ N (integrated χ j l m G κ c σ s T Δ b u r₁ r₂ y a) z‖≤_ at hh
  exact hh.trans_eq (integral_const_mul _ _)

end DirichletWeylBound.AdmissibleShortLocalizedIntegralJets
