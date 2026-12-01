module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedFAllY
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHCoreFMatch

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierRetainedCoreDual
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- Both literal Gaussian carriers of the original H core satisfy the untruncated
nonprincipal bound. The full original character, amplitude and dilation are unchanged. -/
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
      Integrable (fun t : Space=>AdmissibleShortRetainedHCoreFMatch.spectrum χ T Δ M v e k σ d D ρ t*
        SignedHDual.nonprincipal χ w (verticalLine ρ t)) ∧
      ‖AnisotropicProfileError.error χ w (AdmissibleShortRetainedHCoreFMatch.spectrum χ T Δ M v e k σ d D ρ) ρ‖≤
        C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
          Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*
          (∏i,PhysicalProfileDyadic.scales k i^(ρ i))*(q:ℝ)^(3/2+ε)*
          (T^2/center q v.2 (PhysicalProfileDyadic.scales k))^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := CarrierRetainedFAllY.exists_bound hA hprime a ε ha hε hε1 ρ hρ hd hdD
  refine ⟨2*C,by positivity,?_⟩
  intro q _ hq χ hχ w T Δ σ θ M K v e k hT hΔ hDT hσ hk hθ hU
  have hTp := (CarrierCoreFCapScale.selected_height_positive hT).le
  obtain ⟨_,hip,hp⟩ := hb hq χ hχ w T Δ σ T θ M K v e k hT hΔ hDT hσ
    (by simp [abs_of_nonneg hTp]) hk hθ hU
  obtain ⟨_,him,hm⟩ := hb hq χ hχ w T Δ σ (-T) θ M K v e k hT hΔ hDT hσ
    (by simp [abs_of_nonneg hTp]) hk hθ hU
  let F : ℝ → Amplitude := fun b=>CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
  let r := AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/center q v.2 (PhysicalProfileDyadic.scales k))
  have he (t : Space) : AdmissibleShortRetainedHCoreFMatch.spectrum χ T Δ M v e k σ d D ρ t=
      AnisotropicPhysicalKernel.spectrum (PhysicalProfileDyadic.scales k) (F T) ρ r t+
      AnisotropicPhysicalKernel.spectrum (PhysicalProfileDyadic.scales k) (F (-T)) ρ r t := by
    simp only [AdmissibleShortRetainedHCoreFMatch.spectrum,AdmissibleShortRetainedHCoreFMatch.synthesis,
      AnisotropicPhysicalKernel.spectrum,F,r]
    ring
  have hi : Integrable (fun t : Space=>AdmissibleShortRetainedHCoreFMatch.spectrum χ T Δ M v e k σ d D ρ t*
      SignedHDual.nonprincipal χ w (verticalLine ρ t)) := by
    refine (hip.add him).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    rw [he, add_mul]
  have heE : AnisotropicProfileError.error χ w (AdmissibleShortRetainedHCoreFMatch.spectrum χ T Δ M v e k σ d D ρ) ρ=
      AnisotropicPhysicalDual.dual χ w (PhysicalProfileDyadic.scales k) (F T) ρ r+
      AnisotropicPhysicalDual.dual χ w (PhysicalProfileDyadic.scales k) (F (-T)) ρ r := by
    unfold AnisotropicProfileError.error
    simp_rw [he,add_mul]
    rw [integral_add hip him]
    simp only [AnisotropicPhysicalDual.dual,AnisotropicProfileError.error]
    ring
  refine ⟨hi,?_⟩
  rw [heE]
  exact (norm_add_le _ _).trans ((add_le_add hp hm).trans_eq (by ring))

end DirichletWeylBound.CarrierRetainedCoreDual
