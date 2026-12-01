module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreDual

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierRetainedCoreContour
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- Real-contour translation for the genuine compact retained H core. This is only
the nonprincipal factor; no principal pole is discarded. -/
lemma error_eq {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (w : (ZMod q)ˣ) {T Δ σ : ℝ} (hΔ : 1≤Δ) (hDT : Δ≤T) (hσ : σ^2=1)
    (M : ℕ) (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (d D : ℝ) (τ ρ : Fin 4 → ℝ) (hτ : ∀i,1/2<τ i) (hρ : ∀i,1/2<ρ i) :
    AnisotropicProfileError.error χ w
      (verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ
        (AdmissibleShortRetainedHCore.core d D (T/center q v.2 (PhysicalProfileDyadic.scales k)))) τ) τ=
    AnisotropicProfileError.error χ w
      (verticalSpectrum (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ
        (AdmissibleShortRetainedHCore.core d D (T/center q v.2 (PhysicalProfileDyadic.scales k)))) ρ) ρ := by
  apply congrArg (fun z : ℂ=>((2*Real.pi:ℝ)^4:ℂ)⁻¹*z)
  exact ProductMellinShift.nonprincipal_integral_eq hq χ hχ w
    (AdmissibleShortRetainedHSmooth.smooth χ hΔ hDT hσ M v e k
      (AdmissibleShortRetainedHCore.smooth_core d D (T/center q v.2 (PhysicalProfileDyadic.scales k))) (AdmissibleShortRetainedHCore.compact_core d D (T/center q v.2 (PhysicalProfileDyadic.scales k))))
    (fun _=>by norm_num) (AdmissibleShortRetainedHSmooth.support χ T Δ M v e k σ _) τ ρ hτ hρ

/-- Quantitative actual original-H nonprincipal contribution on any initial line to the
right of one half, estimated on rho with the true all-y anisotropic mean. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2<a) (hε : 0<ε) (hε1 : ε≤1)
    (ρ : Fin 4 → ℝ) (hρ : ∀i,a≤ρ i) {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀w : (ZMod q)ˣ,
      ∀ (T Δ σ θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
        (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
      64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
      k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
      ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
      ∀τ : Fin 4 → ℝ,(∀i,1/2<τ i) →
      let P := AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ
        (AdmissibleShortRetainedHCore.core d D (T/center q v.2 (PhysicalProfileDyadic.scales k)))
      Integrable (fun t : Space=>verticalSpectrum P τ t*SignedHDual.nonprincipal χ w (verticalLine τ t)) ∧
      ‖AnisotropicProfileError.error χ w (verticalSpectrum P τ) τ‖≤
        C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
          Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*
          (∏i,PhysicalProfileDyadic.scales k i^(ρ i))*(q:ℝ)^(3/2+ε)*
          (T^2/center q v.2 (PhysicalProfileDyadic.scales k))^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := CarrierRetainedCoreDual.exists_bound hA hprime a ε ha hε hε1 ρ hρ hd hdD
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ w T Δ σ θ M K v e k hT hΔ hDT hσ hk hθ hU τ hτ
  dsimp only
  have hΔT : Δ≤T := by nlinarith
  have hi := ProductMellinShift.integrable_integrand hq χ hχ w
    (AdmissibleShortRetainedHSmooth.smooth χ hΔ hΔT hσ M v e k
      (AdmissibleShortRetainedHCore.smooth_core d D (T/center q v.2 (PhysicalProfileDyadic.scales k))) (AdmissibleShortRetainedHCore.compact_core d D (T/center q v.2 (PhysicalProfileDyadic.scales k))))
    (fun _=>by norm_num) (AdmissibleShortRetainedHSmooth.support χ T Δ M v e k σ _) τ hτ
  refine ⟨hi,?_⟩
  rw [error_eq hq χ hχ w hΔ hΔT hσ M v e k d D τ ρ hτ (fun i=>ha.trans_le (hρ i)),
    AdmissibleShortRetainedHCoreFMatch.vertical_eq χ hT hΔ hΔT hσ hd hdD M v e k hk ρ]
  exact (hb hq χ hχ w T Δ σ θ M K v e k hT hΔ hDT hσ hk hθ hU).2

end DirichletWeylBound.CarrierRetainedCoreContour
