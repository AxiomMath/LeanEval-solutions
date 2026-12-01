module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierRetainedCoreF

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierRetainedCoreFContinuity
open AdmissibleShortTransverseGeometry AdmissibleShortHGaussianNormalized

lemma joint {d D : ℝ} (hd : 0<d) (hdD : d≤D) (ρ : Fin 4 → ℝ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (T Δ σ b θ : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
    (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4)
    (hT : 64*Real.pi≤T) (hΔ : 1≤Δ) (hDT : Δ^2≤T) (hσ : σ^2=1) (hbt : |b|=T)
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) (hθ : 0≤θ)
    (hU : ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k)) :
    Continuous (fun p : Space×ℝ => CarrierSelectedCoreF.value χ T Δ M v e k σ b
      AdmissibleShortRetainedHCompact.cutoff d D (ProductMellin.verticalLine ρ p.1) p.2) := by
  obtain ⟨_,_,hj⟩ := CarrierRetainedCoreF.exists_joint_mass hd hdD ρ
  exact (hj χ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ hU).1

end DirichletWeylBound.CarrierRetainedCoreFContinuity
