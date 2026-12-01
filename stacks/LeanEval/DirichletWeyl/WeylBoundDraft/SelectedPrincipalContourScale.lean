module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedPrincipalTailNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactMellinScaleEnvelope

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedPrincipalContourScale
open Complex Real PhysicalProfileDyadic

/-- The actual compact real-contour scale envelope has a fixed polynomial bound
on the genuine selected geometry, independent of both truncation indices. -/
lemma scale_le {q : ℕ} [NeZero q] {T σ c : ℝ} {K : ℕ}
    {v : DyadicTailSummation.Index} {e : HOctantPoisson.Signs} {k : Index 4}
    (hT : 64*Real.pi≤T) (hσ : σ^2=1) (hc : 0<c) (hc2 : c<1/2)
    (hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))
    (hk : k∈AdmissibleShortRetainedHSelection.selected q T K v e σ) :
    CompactMellinScaleEnvelope.scale (scales k) (1-c) (1+c)≤
      16*SelectedCoreScaleBounds.constant^8*((q:ℝ)*T)^40 := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hQ1 : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hbase : 1≤SelectedCoreScaleBounds.constant*((q:ℝ)*T)^5 :=
    one_le_mul_of_one_le_of_one_le SelectedCoreScaleBounds.constant_one (one_le_pow₀ hQ1)
  have hpow (i : Fin 4) (a : ℝ) (ha0 : 0≤a) (ha2 : a≤2) :
      scales k i^a≤(SelectedCoreScaleBounds.constant*((q:ℝ)*T)^5)^2 :=
    (Real.rpow_le_rpow (scales_pos k i).le (SelectedCoreScaleBounds.scales_le hT hσ hv hk i) ha0).trans
      ((Real.rpow_le_rpow_of_exponent_le hbase ha2).trans_eq (by rw [Real.rpow_two]))
  unfold CompactMellinScaleEnvelope.scale
  calc
    _ ≤ ∏_i : Fin 4,2*(SelectedCoreScaleBounds.constant*((q:ℝ)*T)^5)^2 := by
      apply Finset.prod_le_prod₀ (fun i _=>add_nonneg (Real.rpow_nonneg (scales_pos k i).le _) (Real.rpow_nonneg (scales_pos k i).le _))
      intro i _
      exact (add_le_add (hpow i (1-c) (by linarith) (by linarith))
        (hpow i (1+c) (by linarith) (by linarith))).trans_eq (by ring)
    _ = _ := by simp;ring

end DirichletWeylBound.SelectedPrincipalContourScale
