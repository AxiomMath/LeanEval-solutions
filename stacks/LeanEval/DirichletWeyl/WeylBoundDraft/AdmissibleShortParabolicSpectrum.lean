module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicFullSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortParabolicCentral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortParabolicSpectrum
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized
open scoped ContDiff

/-- Genuine full original selected single-carrier mass, including every compact physical shell. -/
theorem exists_carrier_bound(ρ : Fin 4→ℝ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q),
    ∀(T Δ σ b : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    ∀t : Space 4,(1+‖t‖)^10*
      ‖CompactLogMellin.transform (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff) (verticalLine ρ t)‖≤
      C*Δ^22*(AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*
        (1+T^2/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^11 := by
  let L := CarrierSlopeBounds.lower AdmissibleShortRetainedHGeometry.lower
  have hL : 0<L := CarrierSlopeBounds.lower_pos AdmissibleShortRetainedHGeometry.lower_pos
  let D := 1+4/L
  have hD : 1≤D := by dsimp [D];linarith [show 0≤4/L by positivity]
  have hhigh : 4≤L*D := by
    dsimp [D]
    rw [mul_add,mul_div_cancel₀ _ hL.ne']
    linarith
  obtain ⟨C,hC,hb⟩ := CarrierParabolicFullSpectrum.exists_bound BroadUniformLogProfile.family ρ
    AdmissibleShortRetainedHCompact.compact_parameterSet AdmissibleShortRetainedHCompact.smooth
    (by norm_num : (1/4:ℝ)≤1/4) AdmissibleShortRetainedHCompact.support
    AdmissibleShortRetainedHGeometry.lower_pos AdmissibleShortRetainedHGeometry.upper_pos
    (by positivity : 0≤(16*Real.cosh (1/4))^3) hD hhigh 0 0 0
  refine ⟨C,hC,?_⟩
  intro q hq χ T Δ σ b M K v e k hT hΔ hDT hσ hbt hk
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hp : 0<T := lt_of_lt_of_le (by positivity : (0:ℝ)<64*Real.pi) hT
  have hpar : ∀z∈tsupport (BroadUniformLogProfile.family.value (AdmissibleShortHFullFamily.cutoffs q T M,k)),
      0≤Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))+z 3 ∧
      GaussianTransverseChart.scaled (stationary σ v.2 e (PhysicalProfileDyadic.scales k)) z∈AdmissibleShortRetainedHCompact.parameterSet := by
    intro z hz
    have h := AdmissibleShortRetainedHGeometry.all_parameters hT hk (AdmissibleShortHFullFamily.cutoffs q T M) hz
    exact ⟨h.1,h.2.2.2⟩
  have hx := AdmissibleShortParabolicCentral.phase_bound hk
  rw [←Real.exp_log hX] at hx
  have hξ : ∀z∈BroadUniformLogProfile.family.supportSet,
      AdmissibleShortRetainedHGeometry.lower*Real.exp (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))≤
        AdmissibleShortRetainedHProfile.phaseScale q v e k σ*CubicPhaseMellin.ratio (expPoint z) ∧
      AdmissibleShortRetainedHProfile.phaseScale q v e k σ*CubicPhaseMellin.ratio (expPoint z)≤
        AdmissibleShortRetainedHGeometry.upper*Real.exp (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))) := by
    intro z hz
    simpa only [Real.exp_log hX,AdmissibleShortRetainedHProfile.phaseScale] using
      AdmissibleShortRetainedHGeometry.residual_bounds (AdmissibleShortRetainedHSelection.mem_selected.mp hk).2 hz hX
  simpa only [AdmissibleShortRetainedHCore.carrier,Real.exp_log hX] using
    hb (AdmissibleShortHFullFamily.cutoffs q T M,k) χ σ T Δ b
      (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))
      (Real.log (DyadicRescale.firstScale q v.2)) (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
      (AdmissibleShortRetainedHProfile.phaseScale q v e k σ) (stationary σ v.2 e (PhysicalProfileDyadic.scales k))
      hp hσ hΔ hDT hbt hx hpar hξ

/-- The actual full original H profile has tenth-order radial Mellin decay, including the exact
physical amplitude, Mellin dilation and both original compensated Gaussian carriers. -/
theorem exists_profile_bound (ρ : Fin 4→ℝ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q),
    ∀(T Δ σ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    let H := AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ AdmissibleShortRetainedHCompact.cutoff
    ∀t : Space 4,(1+‖t‖)^10*‖verticalSpectrum H ρ t‖≤
      C*Δ^22*(∏i,(PhysicalProfileDyadic.scales k i)^ρ i)*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*
        (1+T^2/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^11 := by
  obtain ⟨C,hC,hb⟩ := exists_carrier_bound ρ
  refine ⟨2*C,by positivity,?_⟩
  intro q hq χ T Δ σ M K v e k hT hΔ hDT hσ hk
  have hT0 : 0≤T := by nlinarith
  have hDT' : Δ≤T := by nlinarith
  have hκ := AdmissibleShortRetainedHCompact.smooth
  have hκc := AdmissibleShortRetainedHCompact.compact
  let R : ℝ→Space 4→ℂ := fun b t=>CompactLogMellin.transform
    (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ b AdmissibleShortRetainedHCompact.cutoff) (verticalLine ρ t)
  have hp := hb χ T Δ σ T M K v e k hT hΔ hDT hσ (by simp [abs_of_nonneg hT0]) hk
  have hm := hb χ T Δ σ (-T) M K v e k hT hΔ hDT hσ (by simp [abs_of_nonneg hT0]) hk
  have hs : 0≤(∏i,(PhysicalProfileDyadic.scales k i)^ρ i)*
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖ := by
    apply mul_nonneg _ (norm_nonneg _)
    exact Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)
  dsimp only
  intro t
  rw [AdmissibleShortRetainedHSpectrum.vertical_carriers χ hΔ hDT' hσ M v e k hκ hκc,
    MellinSpectrumFourthMass.scaled,norm_mul,norm_mul,MellinScaling.norm_factor _ (PhysicalProfileDyadic.scales_pos k)]
  calc
    _ = ((∏i,(PhysicalProfileDyadic.scales k i)^ρ i)*
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖)*
      ((1+‖t‖)^10*‖R T t+R (-T) t‖) := by dsimp only [R];ring
    _ ≤ ((∏i,(PhysicalProfileDyadic.scales k i)^ρ i)*
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖)*
      ((1+‖t‖)^10*‖R T t‖+(1+‖t‖)^10*‖R (-T) t‖) := by
        apply mul_le_mul_of_nonneg_left _ hs
        exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans_eq (by ring)
    _ ≤ ((∏i,(PhysicalProfileDyadic.scales k i)^ρ i)*
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖)*
      (C*Δ^22*(center q v.2 (scales k))^(-3/2:ℝ)/T*(1+T^2/center q v.2 (scales k))^11+
       C*Δ^22*(center q v.2 (scales k))^(-3/2:ℝ)/T*(1+T^2/center q v.2 (scales k))^11) :=
        mul_le_mul_of_nonneg_left (add_le_add (hp t) (hm t)) hs
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortParabolicSpectrum
