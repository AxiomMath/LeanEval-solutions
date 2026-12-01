module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseSpectrumSmall
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseSpectrumCrude
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSpectrumScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.RapidFourierInterpolation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierTransverseRapidSpectrum
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- Genuine rapid radial vertical-spectrum decay of the actual compact off-annulus packet.
The proof interpolates true small zeroth size with true finite polynomial-loss logarithmic jets. -/
theorem exists_bound {α β θ : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ)
    (M : ℝ) (N : ℕ) {B : ℝ} (hB : 0≤B) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (κ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    (hoff : ∀ w∈tsupport κ, |w|≤1/CarrierSlopeBounds.upper β ∨ 4/CarrierSlopeBounds.lower α≤|w|)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) (ρ : Fin 4 → ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀ Q T Δ σ b u r₁ r₂ x : ℝ, ∀ a : Fin 3 → ℝ,
    1≤Q → 1≤T → T≤Q → 1≤Δ → Δ^2≤T → 0≤u → 2*T≤Real.exp u →
    Q^θ≤T^2/Real.exp u → |x|≤B*Q^2 → σ^2=1 → |b|=T →
    (∀z∈tsupport Ψ, 0≤u+z 3 ∧ α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u ∧ scaled a z∈S) → ∀t : Space,
    (1+‖t‖)^N*‖CompactLogMellin.transform
      (original χ j l m Ψ (fun v => κ (v/(T/Real.exp u))) σ T Δ b u r₁ r₂ x a)
      (ProductMellin.verticalLine ρ t)‖≤C*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
  let K : ℝ := (3*(2*N):ℕ)
  obtain ⟨Cs,hCs,hsmall⟩ := CarrierTransverseSpectrumSmall.exists_bound hα hβ hθ (2*M+K) hS j l m κ hκ hs hoff hΨ hΨc ρ
  obtain ⟨Ch,hCh,hlarge⟩ := CarrierTransverseSpectrumCrude.exists_bound hΨ hΨc ρ (-1) 1 hS (2*N) j l m
  let Iκ : ℝ := ∫v : ℝ,‖κ v‖
  have hIκ : 0≤Iκ := integral_nonneg (fun _ => norm_nonneg _)
  let D : ℝ := Cs+Ch*Iκ*(B+1)^(2*N)+1
  have hD : 0<D := by dsimp [D];positivity
  have hCsD : Cs≤D := by
    dsimp [D]
    nlinarith [show 0≤Ch*Iκ*(B+1)^(2*N) by positivity]
  have hChD : Ch*Iκ*(B+1)^(2*N)≤D := by dsimp [D];linarith
  refine ⟨D,hD,?_⟩
  intro q χ Q T Δ σ b u r₁ r₂ x a hQ hT hTQ hΔ hDT hu hXT hU hx hσ hbt hpar t
  have hQ0 : 0<Q := by linarith
  have hT0 : 0<T := by linarith
  have hΔ0 : 0≤Δ := by linarith
  have hΔQ : Δ≤Q := by nlinarith
  have hR : 0<T/Real.exp u := div_pos hT0 (Real.exp_pos _)
  have hRh : T/Real.exp u≤1/2 := (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have hκR := CarrierScaledCutoff.smooth hκ (T/Real.exp u)
  have hκRc := CarrierScaledCutoff.compact hs hR hRh
  have hκRs := CarrierScaledCutoff.support hs hR hRh
  let g := original χ j l m Ψ (fun v => κ (v/(T/Real.exp u))) σ T Δ b u r₁ r₂ x a
  let A : ℝ := (Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)
  have hA : 0<A := by dsimp [A];positivity
  have hlo : ‖CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)‖≤(D*A)*Q^(-(2*M+K)) := by
    have hh := hsmall χ Q T Δ σ b u r₁ r₂ x a hQ hT hΔ hDT hu hXT hU hσ hbt hpar t
    apply hh.trans
    change Cs*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-(2*M+K))≤_
    dsimp [A]
    calc
      _ ≤ D*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-(2*M+K)) := by gcongr
      _ = _ := by ring
  have hhi : (1+‖t‖)^(2*N)*‖CompactLogMellin.transform g (ProductMellin.verticalLine ρ t)‖≤(D*A)*Q^K := by
    have hh := hlarge _ hκR hκRc hκRs χ σ T Δ b u r₁ r₂ x a hσ hΔ hDT hbt
      (fun z hz => ⟨(hpar z hz).1,(hpar z hz).2.2.2⟩) t
    rw [CarrierScaledCutoff.integral_norm κ hR] at hh
    have hp := CarrierSpectrumScale.polynomial hQ hΔ0 hΔQ hB hx (2*N)
    apply hh.trans
    calc
      _ ≤ Ch*((B+1)^(2*N)*Q^(3*(2*N)))*(Real.exp u)^(-3/2:ℝ)*((T/Real.exp u)*Iκ) := by gcongr
      _ = (Ch*Iκ*(B+1)^(2*N))*A*Q^K := by
        dsimp [A,K]
        rw [Real.rpow_natCast]
        ring
      _ ≤ _ := by gcongr
  have hh := RapidFourierInterpolation.radial_bound hQ0 (norm_nonneg t) (norm_nonneg _)
    (by positivity : 0≤D*A) N hlo hhi
  exact hh.trans_eq (by dsimp [A];ring)

end DirichletWeylBound.CarrierTransverseRapidSpectrum
