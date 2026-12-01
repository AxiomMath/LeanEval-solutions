module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketNearJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketFourierIBP

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.GrowingPacketHeightDecay

open Complex MeasureTheory Set Filter
open ShortPacketEnvelope CenteredExponentialMoments
open scoped ContDiff

/-- The true global derivative mass, using a split of its norm and no differentiated cutoff. -/
theorem exists_derivative_mass (n j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → 0 < y₁ → 0 < y₂ →
      Integrable (iteratedDeriv n (GrowingPacketComplete.rescaledDensity χ j l m s T Δ b y₁ y₂)) ∧
      (∫ u : ℝ, ‖iteratedDeriv n (GrowingPacketComplete.rescaledDensity χ j l m s T Δ b y₁ y₂) u‖) ≤ C*Δ^j := by
  obtain ⟨G,hG,hg⟩ := GrowingPacketComplete.exists_rescaled_derivative_mass n j l m
  obtain ⟨N,hN,hn⟩ := GrowingPacketNearJets.exists_near_derivative_bound n j l m
  obtain ⟨R,hR,hr⟩ := GrowingPacketComplete.exists_rescaled_remote_mass n j l m
  let C := G*8^n+N*(|∫ u : ℝ, base (j+1) u|+1)+R
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ hs hΔ hΔT hb hy₁ hy₂
  have hΔ0 : 0 < Δ := by linarith
  have hDT : Δ ≤ T := by nlinarith
  obtain ⟨hi,hglobal⟩ := hg χ s T Δ b y₁ y₂ hs hΔ hDT hb.le hy₁ hy₂
  refine ⟨hi,?_⟩
  by_cases hT : 8 ≤ T
  · let f := iteratedDeriv n (GrowingPacketComplete.rescaledDensity χ j l m s T Δ b y₁ y₂)
    let S : Set ℝ := {u : ℝ | |u| ≤ T/(2*Δ)}
    have hS : MeasurableSet S := (isClosed_le continuous_abs continuous_const).measurableSet
    have hnear : (∫ u in S, ‖f u‖) ≤ N*(|∫ u : ℝ, base (j+1) u|+1)*Δ^j := by
      calc
        _ ≤ ∫ u in S, N*Δ^j*base (j+1) u := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            ((integrable_base (j+1)).const_mul (N*Δ^j)).restrict
          exact (ae_restrict_iff' hS).mpr (Eventually.of_forall fun u hu =>
            hn χ s T Δ b y₁ y₂ u hs hT hΔ hDT hb hy₁ hy₂ hu)
        _ ≤ ∫ u : ℝ, N*Δ^j*base (j+1) u := setIntegral_le_integral
          ((integrable_base (j+1)).const_mul (N*Δ^j))
          (Eventually.of_forall fun u => by have hh := base_nonneg (j+1) u; positivity)
        _ = N*Δ^j*(∫ u : ℝ, base (j+1) u) := integral_const_mul _ _
        _ ≤ N*Δ^j*(|∫ u : ℝ, base (j+1) u|+1) := by
          gcongr
          exact (le_abs_self _).trans (by linarith)
        _ = _ := by ring
    have hremote : (∫ u in Sᶜ, ‖f u‖) ≤ R*Δ^j := by
      have h := hr χ s T Δ b y₁ y₂ hs hΔ hΔT hb.le hy₁ hy₂
      have he : Sᶜ = GrowingPacketDerivativeTail.remote T Δ := by ext u; simp [S,GrowingPacketDerivativeTail.remote]
      simp only [norm_indicator_eq_indicator_norm] at h
      rw [integral_indicator (GrowingPacketDerivativeTail.measurableSet_remote T Δ)] at h
      rw [he]
      calc
        _ ≤ R*Δ^j*Real.exp (-T/(8*Δ)) := h
        _ ≤ R*Δ^j*1 := by gcongr; exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        _ = _ := by ring
    have hsum := integral_add_compl hS hi.norm
    change (∫ u : ℝ, ‖f u‖) ≤ C*Δ^j
    rw [← hsum]
    apply (add_le_add hnear hremote).trans
    dsimp [C]
    nlinarith [mul_nonneg (by positivity : 0 ≤ G*8^n) (by positivity : 0 ≤ Δ^j)]
  · have h8 : Δ ≤ 8 := by linarith
    calc
      _ ≤ G*Δ^(j+n) := hglobal
      _ ≤ G*(Δ^j*8^n) := by rw [pow_add]; gcongr
      _ ≤ C*Δ^j := by
        dsimp [C]
        have hp : 0 ≤ N*(|∫ u : ℝ, base (j+1) u|+1)+R := by positivity
        nlinarith [mul_nonneg hp (by positivity : 0 ≤ Δ^j)]

lemma normalizedJet_eq_integral {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (s b v : ℝ) {T Δ y₁ y₂ : ℝ} (hT : 0 < T) (hΔ : 0 < Δ) :
    normalizedJet χ j l m s T Δ b y₁ y₂ v =
      GrowingPacketFourierIBP.integral (GrowingPacketComplete.rescaledDensity χ j l m s T Δ b y₁ y₂) (-s*Δ*v) := by
  rw [normalizedJet,ShortPacketRescale.jet_eq_rescaled χ j l m s b y₁ y₂ v hT hΔ,
    ← integral_const_mul,GrowingPacketFourierIBP.integral]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [GrowingPacketComplete.rescaledDensity,ShortPacketRescale.rescaledIntegrand,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  have he : -2*I*((-s*Δ*v : ℝ) : ℂ)*(u : ℂ) = 2*(s : ℂ)*I*((Δ*u : ℝ) : ℂ)*(v : ℂ) := by
    push_cast
    ring
  rw [he]
  ring

/-- Full scaled Fourier decay for the actual mixed packet, at both centers and both signs. -/
theorem exists_scaled_decay (A j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → 0 < y₁ → 0 < y₂ →
      ‖normalizedJet χ j l m s T Δ b y₁ y₂ v‖ ≤ C*Δ^j/(1+Δ*|v|)^A := by
  obtain ⟨C,hC,hc⟩ := exists_derivative_mass 0 j l m
  obtain ⟨D,hD,hd⟩ := exists_derivative_mass A j l m
  refine ⟨2^A*(C+D),by positivity,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  have hΔ0 : 0 < Δ := by linarith
  have hT0 : 0 < T := by nlinarith
  let f := GrowingPacketComplete.rescaledDensity χ j l m s T Δ b y₁ y₂
  have hf : ContDiff ℝ ∞ f := GrowingPacketNearJets.contDiff_rescaledDensity χ j l m s T Δ b hy₁ hy₂
  have hi (r : ℕ) : Integrable (iteratedDeriv r f) := by
    obtain ⟨K,hK,hk⟩ := exists_derivative_mass r j l m
    exact (hk χ s T Δ b y₁ y₂ hs hΔ hΔT hb hy₁ hy₂).1
  have hzero : (∫ u : ℝ, ‖f u‖) ≤ (C+D)*Δ^j := by
    have h := (hc χ s T Δ b y₁ y₂ hs hΔ hΔT hb hy₁ hy₂).2
    simp only [iteratedDeriv_zero] at h
    apply h.trans
    gcongr
    linarith
  have hA : (∫ u : ℝ, ‖iteratedDeriv A f u‖) ≤ (C+D)*Δ^j := by
    apply (hd χ s T Δ b y₁ y₂ hs hΔ hΔT hb hy₁ hy₂).2.trans
    gcongr
    linarith
  have h := GrowingPacketFourierIBP.norm_integral_le_of_masses f A hf hi (by positivity) hzero hA (-s*Δ*v)
  have habs : |s|=1 := by nlinarith [sq_abs s,abs_nonneg s]
  rw [normalizedJet_eq_integral χ j l m s b v hT0 hΔ0]
  simpa only [abs_mul,abs_neg,habs,abs_of_pos hΔ0,one_mul,mul_assoc] using h

/-- The theorem applies to the actual iterated derivatives defining the mixed packet envelope. -/
theorem exists_mixed_scaled_decay (A j l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → 0 < y₁ → 0 < y₂ →
      ‖(y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
        (fun y₁ => envelope χ s T Δ b y₁ y₂ v) y₁) y₂) v‖ ≤ C*Δ^j/(1+Δ*|v|)^A := by
  obtain ⟨C,hC,hbnd⟩ := exists_scaled_decay A j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  have hDT : Δ ≤ T := by nlinarith
  rw [ShortPacketDerivatives.envelope_mixed_deriv χ j l m hs hΔ hDT hb.le hy₁ hy₂]
  exact hbnd χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂

/-- The requested epsilon-loss form follows from the stronger uniform packet estimate. -/
theorem exists_mixed_scaled_decay_epsilon (A j l m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s T Δ b y₁ y₂ v : ℝ),
      s^2=1 → 1 ≤ Δ → Δ^2 ≤ T → |b|=T → 0 < y₁ → 0 < y₂ →
      ‖(y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv j (fun v => iteratedDeriv m (fun y₂ => iteratedDeriv l
        (fun y₁ => envelope χ s T Δ b y₁ y₂ v) y₁) y₂) v‖ ≤ C*Δ^j*T^ε/(1+Δ*|v|)^A := by
  obtain ⟨C,hC,hbnd⟩ := exists_mixed_scaled_decay A j l m
  refine ⟨C,hC,?_⟩
  intro q χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂
  have hT : 1 ≤ T := by nlinarith
  have hp : 1 ≤ T^ε := Real.one_le_rpow hT hε.le
  apply (hbnd χ s T Δ b y₁ y₂ v hs hΔ hΔT hb hy₁ hy₂).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right (by positivity) hp

end DirichletWeylBound.GrowingPacketHeightDecay
