module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHRemainderMatch
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSelectedPhaseBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCarrierCoreParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierBroadPairSpectrumErrors
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierSelectedRemainderBudget

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortLargeURemainder
open Complex Real Set MeasureTheory PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortRetainedHGeometry AdmissibleShortHGaussianNormalized

def series {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(σ : ℝ) : ℂ :=
  AdmissibleShortRetainedHSeries.series χ T Δ M v e k σ
    (AdmissibleShortRetainedHCore.remainder
      (SelectedCarrierCoreParameters.inner upper) (SelectedCarrierCoreParameters.outer lower)
      (AdmissibleShortRetainedHRemainderMatch.radius q T v k))

/-- The actual original compact H remainder, including both carrier signs, has
arbitrary conductor saving on the true selected large-U branch. All geometric,
phase-size and smoothness premises are discharged from its literal definition. -/
theorem exists_packet_bound {Ap : ℝ}(hAp : 2≤Ap)(hprime : PrimeFieldCharacterSumBound Ap)
    (θ E : ℝ)(hθ : 0<θ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(σ : ℝ),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (scales k) →
    ‖series χ T Δ M v e k σ‖≤C*(q:ℝ)^6*
      (∏i,(scales k i)^(1+(1/2:ℝ)))*
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*((q:ℝ)*T)^(-E) := by
  let d := SelectedCarrierCoreParameters.inner upper
  let D := SelectedCarrierCoreParameters.outer lower
  obtain ⟨hd,hds,hdl,hD,hDh,_⟩ := SelectedCarrierCoreParameters.geometry lower_pos upper_pos
  obtain ⟨Ce,hCe,he⟩ := CarrierBroadPairSpectrumErrors.exists_bound hAp hprime (1/2) (by norm_num)
    lower_pos upper_pos hθ hd hds hdl hD hDh (by norm_num : (1/4:ℝ)≤1/4) E
    (StationaryCompactFrequency.compact_scaledBox 2 (1/4)) 0 0 0
    AdmissibleShortRetainedHCompact.cutoff AdmissibleShortRetainedHCompact.smooth
    AdmissibleShortRetainedHCompact.support
    (B:=(16*Real.cosh (1/4))^3) (by positivity)
  refine ⟨Ce*CarrierSelectedRemainderBudget.constant,
    mul_pos hCe CarrierSelectedRemainderBudget.constant_pos,?_⟩
  intro q iq hq χ hχ T Δ M K v e k σ hT hΔ hDT hσ hk hU
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hT0 : 0≤T := by linarith
  have hΔT : Δ≤T := by nlinarith
  have hX := center_pos q v.2 _ (scales_pos k)
  have hcenter := center_lower hk
  have hx := AdmissibleShortSelectedPhaseBound.phase_le hT1 hθ.le hk hU
  have hb := he (AdmissibleShortHFullFamily.cutoffs q T M) k hq χ hχ T Δ σ T
    (Real.log (center q v.2 (scales k)))
    (Real.log (DyadicRescale.firstScale q v.2))
    (Real.log (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))
    (AdmissibleShortRetainedHProfile.phaseScale q v e k σ) (stationary σ v.2 e (scales k))
    hT1 hΔ hDT (by simpa only [Real.exp_log hX] using hcenter)
    (by simpa only [Real.exp_log hX] using hU) hx hσ (abs_of_nonneg hT0)
    (by
      intro z hz
      simpa only [Real.exp_log hX,AdmissibleShortRetainedHCompact.parameterSet] using all_parameters hT hk (AdmissibleShortHFullFamily.cutoffs q T M) hz)
    (scales k) (scales_pos k)
    (AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k))
    (AdmissibleShortHProfile.twist q false e)
  have hgeom := CarrierSelectedRemainderBudget.geometric_le hT1 hX hcenter
  have hprod : 0≤∏i,(scales k i)^(1+(1/2:ℝ)) :=
    Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (scales_pos k i).le _)
  have hQ0 : 0≤(q:ℝ)*T := mul_nonneg (Nat.cast_nonneg _) hT0
  unfold series
  rw [AdmissibleShortRetainedHRemainderMatch.series_eq hq χ hχ hΔ hΔT hσ M v e k
    d D (fun _ => 1+(1/2:ℝ)) (fun _ => by norm_num)]
  refine ((norm_add_le _ _).trans hb).trans ?_
  simp only [Real.exp_log hX]
  calc
    _ = (Ce*(q:ℝ)^6*(∏i,(scales k i)^(1+(1/2:ℝ)))*
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*((q:ℝ)*T)^(-E))*
      ((center q v.2 (scales k))^(-3/2:ℝ)*(T/center q v.2 (scales k))) := by ring
    _ ≤ (Ce*(q:ℝ)^6*(∏i,(scales k i)^(1+(1/2:ℝ)))*
      ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*((q:ℝ)*T)^(-E))*
      CarrierSelectedRemainderBudget.constant := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortLargeURemainder
