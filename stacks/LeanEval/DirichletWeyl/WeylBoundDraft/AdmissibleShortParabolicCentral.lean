module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicCentralMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinSpectrumFourthMassAdd

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortParabolicCentral
open Complex Real Set MeasureTheory ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortHGaussianNormalized
open scoped ContDiff

/-- The actual central physical cutoff at the Fresnel plus stationary radius. -/
def cutoff (q : ℕ)(T : ℝ)(v : DyadicTailSummation.Index)(k : Index 4)(D : ℝ) : ℝ→ℂ :=
  CarrierParabolicCutoff.central AdmissibleShortRetainedHCompact.cutoff
    (D*CarrierParabolicScale.radius T (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))

lemma smooth_cutoff (q : ℕ)(T : ℝ)(v : DyadicTailSummation.Index)(k : Index 4)(D : ℝ) :
    ContDiff ℝ ∞ (cutoff q T v k D) := CarrierParabolicCutoff.smooth AdmissibleShortRetainedHCompact.smooth _

lemma compact_cutoff (q : ℕ)(T : ℝ)(v : DyadicTailSummation.Index)(k : Index 4)(D : ℝ) :
    HasCompactSupport (cutoff q T v k D) := CarrierParabolicCutoff.compact AdmissibleShortRetainedHCompact.compact _

lemma phase_bound {q : ℕ}[NeZero q]{K : ℕ}{T σ : ℝ}{v : DyadicTailSummation.Index}
    {e : Signs}{k : Index 4}(hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) :
    |AdmissibleShortRetainedHProfile.phaseScale q v e k σ|≤
      (16*Real.cosh (1/4))^3*AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k) := by
  have hX := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hp := AdmissibleShortRetainedHGeometry.product_bounds
    (AdmissibleShortRetainedHSelection.mem_selected.mp hk).2
  have hnonneg : 0≤stationary σ v.2 e (PhysicalProfileDyadic.scales k) 0*
      stationary σ v.2 e (PhysicalProfileDyadic.scales k) 1*stationary σ v.2 e (PhysicalProfileDyadic.scales k) 2 := by linarith [hp.1]
  rw [AdmissibleShortRetainedHProfile.phaseScale,abs_of_nonneg (mul_nonneg hX.le hnonneg),mul_comm]
  exact mul_le_mul_of_nonneg_right hp.2 hX.le

/-- Literal selected single-carrier mass, with a fixed tenth-power transition cost. -/
theorem exists_carrier_bound {D : ℝ}(hD : 0<D)(ρ : Fin 4→ℝ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q),
    ∀(T Δ σ b : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    Integrable (fun t : Space 4=>(1+‖verticalLine ρ t‖)^4*
      ‖CompactLogMellin.transform (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ b (cutoff q T v k D)) (verticalLine ρ t)‖) ∧
    (∫t : Space 4,(1+‖verticalLine ρ t‖)^4*
      ‖CompactLogMellin.transform (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ b (cutoff q T v k D)) (verticalLine ρ t)‖)≤
      C*(AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*
        (1+T^2/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^10 := by
  have hs : Function.support AdmissibleShortRetainedHCompact.cutoff⊆Icc (-1:ℝ) 1 := by
    intro w hw
    have h := AdmissibleShortRetainedHCompact.support hw
    constructor <;> linarith [h.1,h.2]
  obtain ⟨C,hC,hb⟩ := CarrierParabolicCentralMass.exists_bound BroadUniformLogProfile.family ρ
    AdmissibleShortRetainedHCompact.compact_parameterSet 0 0 0 AdmissibleShortRetainedHCompact.smooth hs
    (by positivity : 0≤(16*Real.cosh (1/4))^3) hD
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
  have hx := phase_bound hk
  rw [←Real.exp_log hX] at hx
  simpa only [AdmissibleShortRetainedHCore.carrier,cutoff,Real.exp_log hX] using
    hb (AdmissibleShortHFullFamily.cutoffs q T M,k) χ σ T Δ b
      (Real.log (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k)))
      (Real.log (DyadicRescale.firstScale q v.2)) (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
      (AdmissibleShortRetainedHProfile.phaseScale q v e k σ) (stationary σ v.2 e (PhysicalProfileDyadic.scales k))
      hp hσ hΔ hDT hbt hx hpar

/-- Original physical H central-profile mass, retaining exact amplitude, dilation and both b signs. -/
theorem exists_profile_bound {D : ℝ}(hD : 0<D)(ρ : Fin 4→ℝ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q),
    ∀(T Δ σ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    let H := AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ (cutoff q T v k D)
    Integrable (fun t : Space 4=>(1+‖verticalLine ρ t‖)^4*‖verticalSpectrum H ρ t‖) ∧
    (∫t : Space 4,(1+‖verticalLine ρ t‖)^4*‖verticalSpectrum H ρ t‖)≤
      C*(∏i,(PhysicalProfileDyadic.scales k i)^ρ i)*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖*
        (AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^(-3/2:ℝ)/T*
        (1+T^2/AdmissibleShortHGaussianNormalized.center q v.2 (PhysicalProfileDyadic.scales k))^10 := by
  obtain ⟨C,hC,hb⟩ := exists_carrier_bound hD ρ
  refine ⟨2*C,by positivity,?_⟩
  intro q hq χ T Δ σ M K v e k hT hΔ hDT hσ hk
  have hT0 : 0≤T := by nlinarith
  have hDT' : Δ≤T := by nlinarith
  have hκ := smooth_cutoff q T v k D
  have hκc := compact_cutoff q T v k D
  let R : ℝ→Space 4→ℂ := fun b t=>CompactLogMellin.transform
    (AdmissibleShortRetainedHCore.carrier χ T Δ M v e k σ b (cutoff q T v k D)) (verticalLine ρ t)
  have hmeas (b : ℝ)(hbt : |b|≤T) : AEStronglyMeasurable (R b) :=
    (CarrierTransverseRapidMass.continuous_spectrum
      (AdmissibleShortRetainedHSmooth.smooth_carrier χ hΔ hDT' hbt M v e k σ hκ hκc)
      (AdmissibleShortRetainedHSpectrum.compact_carrier χ T Δ M v e k σ b _) ρ).aestronglyMeasurable
  obtain ⟨hi₁,hm₁⟩ := hb χ T Δ σ T M K v e k hT hΔ hDT hσ (by simp [abs_of_nonneg hT0]) hk
  obtain ⟨hi₂,hm₂⟩ := hb χ T Δ σ (-T) M K v e k hT hΔ hDT hσ (by simp [abs_of_nonneg hT0]) hk
  have hmT := hmeas T (by simp [abs_of_nonneg hT0])
  have hmneg := hmeas (-T) (by simp [abs_of_nonneg hT0])
  have hi := MellinSpectrumFourthMassAdd.integrable ρ (R T) (R (-T)) hmT hmneg hi₁ hi₂
  have hm := (MellinSpectrumFourthMassAdd.mass_le ρ (R T) (R (-T)) hmT hmneg hi₁ hi₂).trans
    (add_le_add hm₁ hm₂)
  dsimp only
  rw [AdmissibleShortRetainedHSpectrum.vertical_carriers χ hΔ hDT' hσ M v e k hκ hκc]
  refine ⟨MellinSpectrumFourthMass.integrable _ (PhysicalProfileDyadic.scales_pos k) _ ρ _ hi,?_⟩
  rw [MellinSpectrumFourthMass.mass_eq _ (PhysicalProfileDyadic.scales_pos k)]
  have hs : 0≤(∏i,(PhysicalProfileDyadic.scales k i)^ρ i)*
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)‖ := by
    apply mul_nonneg _ (norm_nonneg _)
    exact Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)
  exact (mul_le_mul_of_nonneg_left hm hs).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortParabolicCentral
