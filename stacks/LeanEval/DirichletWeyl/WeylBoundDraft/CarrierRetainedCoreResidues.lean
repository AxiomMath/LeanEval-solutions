module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreContour

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierRetainedCoreResidues
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- The literal H-core arithmetic series, with its full principal residue contribution
explicitly subtracted, satisfies the all-y nonprincipal bound. The residue term is not estimated. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2<a) (hε : 0<ε) (hε1 : ε≤1)
    (ρ : Fin 4 → ℝ) (hρ : ∀i,a≤ρ i) {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀ (T Δ σ θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
        (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
      64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
      k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
      ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
      ∀c : ℝ,0<c → c<1/2 →
      let κ := AdmissibleShortRetainedHCore.core d D (T/center q v.2 (PhysicalProfileDyadic.scales k))
      let P := AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ
      ‖AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ κ-
        ((2*Real.pi:ℝ)^4:ℂ)⁻¹*PrincipalResidueBound.residueSum χ P c‖≤
        C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
          Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*
          (∏i,PhysicalProfileDyadic.scales k i^(ρ i))*(q:ℝ)^(3/2+ε)*
          (T^2/center q v.2 (PhysicalProfileDyadic.scales k))^(1+ε) := by
  obtain ⟨C,hC,hb⟩ := CarrierRetainedCoreContour.exists_bound hA hprime a ε ha hε hε1 ρ hρ hd hdD
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ T Δ σ θ M K v e k hT hΔ hDT hσ hk hθ hU c hc hc1
  dsimp only
  have hΔT : Δ≤T := by nlinarith
  have hρ' : ∀i,1/2<ρ i := fun i=>ha.trans_le (hρ i)
  have hb' := (hb hq χ hχ (AdmissibleShortHProfile.twist q false e) T Δ σ θ M K v e k
    hT hΔ hDT hσ hk hθ hU ρ hρ').2
  have he := AdmissibleShortRetainedHSpectrum.series_eq_residues hq χ hχ hΔ hΔT hσ M v e k
    (AdmissibleShortRetainedHCore.smooth_core d D (T/center q v.2 (PhysicalProfileDyadic.scales k)))
    (AdmissibleShortRetainedHCore.compact_core d D (T/center q v.2 (PhysicalProfileDyadic.scales k))) hc hc1 ρ hρ'
  rw [he]
  convert hb' using 1
  congr 1
  unfold AnisotropicProfileError.error
  ring

end DirichletWeylBound.CarrierRetainedCoreResidues
