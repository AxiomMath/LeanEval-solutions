module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreScaleBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedCorePacketCount
open Real PhysicalProfileDyadic SelectedCoreScaleBounds

/-- Genuine stationary selection has logarithmic dyadic size, expressed as an arbitrarily
small Q-power. The constant is independent of the arbitrary physical truncation K. -/
theorem exists_bound (η : ℝ) (hη : 0<η) :
    ∃C : ℝ,0<C ∧ ∀(q : ℕ) [NeZero q] (T σ : ℝ) (K : ℕ)
      (v : DyadicTailSummation.Index) (e : HOctantPoisson.Signs),
      64*Real.pi≤T → σ^2=1 → v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) →
      ((AdmissibleShortRetainedHSelection.selected q T K v e σ).card:ℝ)≤C*((q:ℝ)*T)^η := by
  obtain ⟨C,hC,hb⟩ := DyadicScaleCount.exists_card_bound 4 (L:=(5:ℝ)) (by norm_num) hη
  have hconst : 0<constant := constant_pos
  refine ⟨C*(2*constant)^η,by positivity,?_⟩
  intro q _ T σ K v e hT hσ hv
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 2≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hC1 : 1≤2*constant := by linarith [constant_one]
  have hR : 1≤(2*constant)*((q:ℝ)*T) := one_le_mul_of_one_le_of_one_le hC1 (by linarith)
  have hpow : 2*constant≤(2*constant)^5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hC1 (show 1≤5 by decide)
  have hh := hb ((2*constant)*((q:ℝ)*T)) hR
    (AdmissibleShortRetainedHSelection.selected q T K v e σ) (by
      intro k hk i
      have hl := scales_le hT hσ hv hk i
      calc
        (2:ℝ)^(k i)=2*scales k i := by unfold scales;ring
        _ ≤ 2*(constant*((q:ℝ)*T)^5) := mul_le_mul_of_nonneg_left hl (by norm_num)
        _ ≤ (2*constant)^5*((q:ℝ)*T)^5 := by nlinarith [mul_le_mul_of_nonneg_right hpow (show 0≤((q:ℝ)*T)^5 by positivity)]
        _ = _ := by rw [Real.rpow_ofNat];ring)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hh
  exact hh.trans_eq (by ring)

end DirichletWeylBound.SelectedCorePacketCount
