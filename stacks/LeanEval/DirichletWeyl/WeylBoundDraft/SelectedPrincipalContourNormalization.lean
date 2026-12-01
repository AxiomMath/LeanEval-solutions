module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPrincipalChosenRadius
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedPrincipalContourScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedPrincipalContourNormalization
open Complex Real Set MeasureTheory PhysicalProfileDyadic

/-- Original amplitudes and every Mellin dilation factor are absorbed while retaining
exactly the original harmonic coefficient for the outer sum. -/
theorem exists_bound {d D : ℝ} (hd : 0<d) (hdD : d≤D) (c B θ E : ℝ) (hc : 0<c) (hc2 : c<1/2) (hB : 0≤B) (hθ : 0<θ) :
    ∃τ : ℝ,0<τ ∧ ∃C : ℝ,0<C ∧
    ∀(q : ℕ) [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : HOctantPoisson.Signs)(k : Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → Δ≤T^(θ/2) →
    v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    ((q:ℝ)*T)^θ≤T^2/AdmissibleShortHGaussianNormalized.center q v.2 (scales k) →
    ‖CarrierPrincipalContourRemainder.term χ T Δ M v e k σ b d D c
      (PrincipalContourRadius.radius τ (T^2/AdmissibleShortHGaussianNormalized.center q v.2 (scales k))) B‖≤
      C*‖AdmissibleShortHFullFamily.coefficient q v‖*((q:ℝ)*T)^(-E) := by
  obtain ⟨τ,hτ,C,hC,ht⟩ := CarrierPrincipalChosenRadius.exists_bound c B θ (E+47) hc hc2 hB hθ hd hdD
  refine ⟨τ,hτ,C*16*SelectedCoreScaleBounds.constant^8*(4/Real.pi),by positivity [SelectedCoreScaleBounds.constant_pos],?_⟩
  intro q iq hq χ hχ T Δ σ b M K v e k hT hΔ hDT hσ hbt hwidth hv hk hU
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT1 : 1≤T := by nlinarith [Real.pi_gt_three]
  have hQ2 : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hQ0 : 0<(q:ℝ)*T := by linarith
  have hprod := SelectedPrincipalContourScale.scale_le hT hσ hc hc2 hv hk
  have hamp := AdmissibleShortRetainedAmplitudeBound.amplitude_le χ hT1 hΔ hDT hQ2 hv k
  have hp : ((q:ℝ)*T)^40*((q:ℝ)*T)^7*((q:ℝ)*T)^(-(E+47))=((q:ℝ)*T)^(-E) := by
    rw [←Real.rpow_natCast _ 40,←Real.rpow_natCast _ 7,←Real.rpow_add hQ0,←Real.rpow_add hQ0]
    congr 1
    norm_num
  calc
    _ ≤ C*(CompactMellinScaleEnvelope.scale (scales k) (1-c) (1+c))*‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖*((q:ℝ)*T)^(-(E+47)) :=
      ht hq χ hχ T Δ σ b M K v e k hT hΔ hDT hσ hbt hwidth hk hU
    _ ≤ C*(16*SelectedCoreScaleBounds.constant^8*((q:ℝ)*T)^40)*
        ((4/Real.pi)*‖AdmissibleShortHFullFamily.coefficient q v‖*((q:ℝ)*T)^7)*((q:ℝ)*T)^(-(E+47)) := by
      gcongr
    _ = (C*16*SelectedCoreScaleBounds.constant^8*(4/Real.pi))*‖AdmissibleShortHFullFamily.coefficient q v‖*
        (((q:ℝ)*T)^40*((q:ℝ)*T)^7*((q:ℝ)*T)^(-(E+47))) := by ring
    _ = _ := by rw [hp]

end DirichletWeylBound.SelectedPrincipalContourNormalization
