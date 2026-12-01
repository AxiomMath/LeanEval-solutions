module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedFEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.AnisotropicPhysicalDual
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierAllYScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierRetainedFAllY
open Complex Real MeasureTheory Set ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- The literal selected retained F discharges the transverse-envelope premise of the
untruncated nonprincipal mean theorem, with every physical scale and amplitude retained. -/
theorem exists_bound {A : ℝ} (hA : 2≤A) (hprime : PrimeFieldCharacterSumBound A)
    (a ε : ℝ) (ha : 1/2<a) (hε : 0<ε) (hε1 : ε≤1)
    (ρ : Fin 4 → ℝ) (hρ : ∀i,a≤ρ i) {d D : ℝ} (hd : 0<d) (hdD : d≤D) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} [NeZero q],q.IsCubeFree' →
      ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive → ∀w : (ZMod q)ˣ,
      ∀ (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
        (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
      64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
      k∈AdmissibleShortRetainedHSelection.selected q T K v e σ → 0≤θ →
      ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
      let F := CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D
      let r := AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/center q v.2 (PhysicalProfileDyadic.scales k))
      Integrable (fun p : Space×ℝ=>AnisotropicPhysicalKernel.kernel (PhysicalProfileDyadic.scales k) F ρ r p.1 p.2*
        SignedHDual.nonprincipal χ w (shift ρ p.1 p.2)) ∧
      Integrable (fun t : Space=>AnisotropicPhysicalKernel.spectrum (PhysicalProfileDyadic.scales k) F ρ r t*
        SignedHDual.nonprincipal χ w (verticalLine ρ t)) ∧
      ‖AnisotropicPhysicalDual.dual χ w (PhysicalProfileDyadic.scales k) F ρ r‖≤
        C*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
          Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*
          (∏i,PhysicalProfileDyadic.scales k i^(ρ i))*(q:ℝ)^(3/2+ε)*
          (T^2/center q v.2 (PhysicalProfileDyadic.scales k))^(1+ε) := by
  obtain ⟨Cd,hCd,hdual⟩ := AnisotropicPhysicalDual.exists_bound hA hprime a ε ha hε hε1
  obtain ⟨Ce,hCe,he⟩ := CarrierRetainedFEnvelope.exists_bound hd hdD ρ
  obtain ⟨J,hJ,hJb⟩ := AnisotropicRadialEnvelope.exists_mass
  refine ⟨Cd*J*Ce*(1+2*Real.pi)^2,by positivity,?_⟩
  intro q _ hq χ hχ w T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  dsimp only
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hTp := CarrierCoreFCapScale.selected_height_positive hT
  obtain ⟨_,_,hU1,_⟩ := CarrierSelectedCoreF.parameters hT hk hθ hU (AdmissibleShortHFullFamily.cutoffs q T M)
  rw [Real.exp_log hX] at hU1
  obtain ⟨hc,hr⟩ := he χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU
  let B : ℝ := Ce*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
    Δ^9*(center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T
  have hB : 0≤B := by dsimp [B];positivity
  obtain ⟨hgi,hgm⟩ := hJb B hB
  obtain ⟨hi,his,hb⟩ := hdual q hq χ hχ w ρ hρ (PhysicalProfileDyadic.scales k)
    (PhysicalProfileDyadic.scales_pos k)
    (CarrierSelectedCoreF.value χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff d D) hc
    (AnisotropicRadialEnvelope.envelope B) (AnisotropicRadialEnvelope.nonneg hB)
    (J*B) (1+2*Real.pi*(T^2/center q v.2 (PhysicalProfileDyadic.scales k)))
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ/(T^2/center q v.2 (PhysicalProfileDyadic.scales k)))
    (CarrierAllYScale.width_one hU1) hgi hgm (AnisotropicRadialEnvelope.tail_bound hr)
  refine ⟨hi,his,hb.trans ?_⟩
  have hscale : 0≤∏i,PhysicalProfileDyadic.scales k i^(ρ i) :=
    Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)
  have hw := CarrierAllYScale.width_growth hU1 hε.le hε1
  have hh := mul_le_mul_of_nonneg_left hw (show 0≤Cd*(J*B)*
    (∏i,PhysicalProfileDyadic.scales k i^(ρ i))*(q:ℝ)^(3/2+ε) by positivity)
  exact hh.trans_eq (by dsimp [B];ring)

end DirichletWeylBound.CarrierRetainedFAllY
