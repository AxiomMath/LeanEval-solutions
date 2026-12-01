module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGaussianBound
open AdmissibleShortIndependentGeometry AdmissibleShortGaussianAmplitude TriplePhaseStationaryJets

lemma exists_amplitude_decay_up_to {K : Set Domain} (hK : IsCompact K) (M N j l m : ℕ) :
    ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b Y₁ Y₂ : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → ∀ n ≤ N, ∀ x : Param × TriplePhaseGeometry.Vector,
      project (coordinates x)∈K →
      ‖iteratedFDeriv ℝ n (amplitude χ j l m s T Δ b Y₁ Y₂) x‖ ≤ C/(1+|x.1 4|)^M := by
  induction N with
  | zero =>
    obtain ⟨C,hC,hb⟩ := exists_decay hK M 0 j l m
    refine ⟨C,hC,?_⟩
    intro q χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt n hn x hx
    have hn : n=0 := by omega
    subst n
    exact hb χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt x hx
  | succ N ih =>
    obtain ⟨C,hC,hb⟩ := ih
    obtain ⟨D,hD,hd⟩ := exists_decay hK M (N+1) j l m
    refine ⟨C+D,by positivity,?_⟩
    intro q χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt n hn x hx
    by_cases hN : n ≤ N
    · exact (hb χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt n hN x hx).trans (by gcongr; linarith)
    · have hn : n=N+1 := by omega
      subst n
      exact (hd χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt x hx).trans (by gcongr; linarith)

/-- The genuine corrected moving Gaussian packet, with all five parameters left independent. -/
def packet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u : ℝ) (p : Param) : ℂ :=
  TriplePhaseParameterJets.family σ (amplitude χ j l m s T Δ b Y₁ Y₂) u p

lemma contDiff_packet {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ : ℝ) {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T)
    (hb : |b| ≤ T) (Y₁ Y₂ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ × Param => packet χ j l m σ s T Δ b Y₁ Y₂ x.1 x.2) :=
  TriplePhaseParameterJets.contDiff_family σ (contDiff_amplitude χ j l m hs hΔ hDT hb Y₁ Y₂)
    compact_commonSupport (amplitude_zero χ j l m s T Δ b Y₁ Y₂)

/-- All full parameter/logarithmic-scale jets of the actual corrected Gaussian packet retain both
sharp X^(-3/2) and arbitrary w-decay. Constants precede all character and analytic scales. -/
theorem exists_bound {K : Set Domain} (hK : IsCompact K) (M J n j l m : ℕ) :
    ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b Y₁ Y₂ : ℝ),
      σ^2=1 → s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → ∀ p : Param,
      (∀ z∈commonSupport, project (coordinates (p,z))∈K) → ∀ X : ℝ, 1 ≤ X →
      ‖iteratedFDeriv ℝ J (fun u => iteratedFDeriv ℝ n (packet χ j l m σ s T Δ b Y₁ Y₂ u) p)
        (Real.log X)‖ ≤ C*X^(-3/2 : ℝ)/(1+|p 4|)^M := by
  obtain ⟨C,hC,hb⟩ := TriplePhaseLocalJointJetBound.exists_bound (d := 5) J
  obtain ⟨B,hB,hamp⟩ := exists_amplitude_decay_up_to hK M (n+(2*J+4)) j l m
  refine ⟨C*(volume commonSupport).toReal*B+1,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ hσ hs hΔ hDT hbt p hp X hX
  have hDT' : Δ ≤ T := by nlinarith
  have hden : 0<(1+|p 4|)^M := by positivity
  have h := hb σ hσ (amplitude χ j l m s T Δ b Y₁ Y₂)
    (contDiff_amplitude χ j l m hs hΔ hDT' hbt.le Y₁ Y₂)
    commonSupport compact_commonSupport (amplitude_zero χ j l m s T Δ b Y₁ Y₂)
    n p (B/(1+|p 4|)^M) (div_nonneg hB.le hden.le)
    (fun k hk z hz => hamp χ s T Δ b Y₁ Y₂ hs hΔ hDT hbt (n+k) (by omega) (p,z) (hp z hz)) X hX
  apply h.trans
  calc
    _ = (C*(volume commonSupport).toReal*B)*X^(-3/2 : ℝ)/(1+|p 4|)^M := by ring
    _ ≤ _ := by gcongr; linarith

end DirichletWeylBound.AdmissibleShortGaussianBound
