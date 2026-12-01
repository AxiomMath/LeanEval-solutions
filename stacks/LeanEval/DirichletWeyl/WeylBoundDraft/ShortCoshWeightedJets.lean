module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortCoshMixedJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshWeightedMixedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.ShortCoshWeightedJets
open ShortCoshMixedJets

def weightedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℝ → ℂ)
    (l m : ℕ) (T Δ y₁ y₂ : ℝ) : ℂ := ∫ v in Ioi (0 : ℝ), w v*realJet χ 0 l m T Δ y₁ y₂ v

lemma continuous_realJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    Continuous (realJet χ 0 l m T Δ y₁ y₂) :=
  continuous_iff_continuousAt.mpr (fun v => (hasDerivAt_realJet_v χ 0 l m hΔ hΔT hy₁ hy₂ v).continuousAt)

lemma exists_local_decay (l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ b c y₁ y₂ v : ℝ),
      1 ≤ Δ → Δ ≤ T → 0 < b → 0 < c → b ≤ y₁ → c ≤ y₂ → 0 ≤ v →
      ‖realJet χ 0 l m T Δ y₁ y₂ v‖ ≤ (C/(b^l*c^m))*Real.exp (-v/2) := by
  obtain ⟨C,hC,hb⟩ := ShortCoshAmplitude.exists_jet_bound 0 l m
  refine ⟨C,hC,fun {q} χ T Δ b c y₁ y₂ v hΔ hΔT hb0 hc0 hy₁ hy₂ hv => ?_⟩
  have hy₁0 := hb0.trans_le hy₁
  have hy₂0 := hc0.trans_le hy₂
  have h := hb χ T Δ y₁ y₂ v hΔ hΔT hy₁0 hy₂0
  rw [← scaled_realJet χ 0 l m T Δ v hy₁0 hy₂0] at h
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy₁0,
    abs_of_pos hy₂0,pow_zero,mul_one,abs_of_nonneg hv] at h
  have hm : b^l*c^m*‖realJet χ 0 l m T Δ y₁ y₂ v‖ ≤
      y₁^l*y₂^m*‖realJet χ 0 l m T Δ y₁ y₂ v‖ := by gcongr
  rw [show (C/(b^l*c^m))*Real.exp (-v/2) = (C*Real.exp (-v/2))/(b^l*c^m) by ring]
  apply (le_div_iff₀ (mul_pos (pow_pos hb0 l) (pow_pos hc0 m))).mpr
  simpa only [mul_comm] using hm.trans h

lemma integrable_weightedJet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {w : ℝ → ℂ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K) (hwb : ∀ v, ‖w v‖ ≤ K)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    IntegrableOn (fun v => w v*realJet χ 0 l m T Δ y₁ y₂ v) (Ioi (0 : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_local_decay l m
  apply (CoshWeightedMixedJets.integrable_decay (K*(C/(y₁^l*y₂^m)))).mono'
    ((hw.mul (continuous_realJet χ l m hΔ hΔT hy₁ hy₂)).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  change ‖w v*realJet χ 0 l m T Δ y₁ y₂ v‖ ≤ _
  rw [norm_mul]
  calc
    _ ≤ K*((C/(y₁^l*y₂^m))*Real.exp (-v/2)) :=
      mul_le_mul (hwb v) (hb χ T Δ y₁ y₂ y₁ y₂ v hΔ hΔT hy₁ hy₂ le_rfl le_rfl (le_of_lt hv)) (norm_nonneg _) hK
    _ = _ := by ring

lemma hasDerivAt_weightedJet_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {w : ℝ → ℂ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K) (hwb : ∀ v, ‖w v‖ ≤ K)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    HasDerivAt (fun y₁ => weightedJet χ w l m T Δ y₁ y₂)
      (weightedJet χ w (l+1) m T Δ y₁ y₂) y₁ := by
  obtain ⟨C,hC,hb⟩ := exists_local_decay (l+1) m
  have hn : Ioi (y₁/2) ∈ 𝓝 y₁ := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ z in 𝓝 y₁, AEStronglyMeasurable
      (fun v => w v*realJet χ 0 l m T Δ z y₂ v) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hn] with z hz
    exact ((hw.mul (continuous_realJet χ l m hΔ hΔT (by change y₁/2 < z at hz; linarith) hy₂)).aestronglyMeasurable.restrict)
  have hb' : ∀ᵐ v : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ z ∈ Ioi (y₁/2),
      ‖w v*realJet χ 0 (l+1) m T Δ z y₂ v‖ ≤
        (K*(C/((y₁/2)^(l+1)*y₂^m)))*Real.exp (-v/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv z hz
    rw [norm_mul]
    calc
      _ ≤ K*((C/((y₁/2)^(l+1)*y₂^m))*Real.exp (-v/2)) :=
        mul_le_mul (hwb v) (hb χ T Δ (y₁/2) y₂ z y₂ v hΔ hΔT (by positivity) hy₂ hz.le le_rfl hv.le) (norm_nonneg _) hK
      _ = _ := by ring
  have hd : ∀ᵐ v : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ z ∈ Ioi (y₁/2),
      HasDerivAt (fun z => w v*realJet χ 0 l m T Δ z y₂ v)
        (w v*realJet χ 0 (l+1) m T Δ z y₂ v) z :=
    Eventually.of_forall (fun v z hz => (hasDerivAt_realJet_y1 χ 0 l m hΔ hΔT
      (by change y₁/2 < z at hz; linarith) hy₂ v).const_mul _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_weightedJet χ l m hw hK hwb hΔ hΔT hy₁ hy₂)
    ((hw.mul (continuous_realJet χ (l+1) m hΔ hΔT hy₁ hy₂)).aestronglyMeasurable.restrict)
    hb' (CoshWeightedMixedJets.integrable_decay _) hd).2

lemma hasDerivAt_weightedJet_y2 {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {w : ℝ → ℂ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K) (hwb : ∀ v, ‖w v‖ ≤ K)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    HasDerivAt (fun y₂ => weightedJet χ w l m T Δ y₁ y₂)
      (weightedJet χ w l (m+1) T Δ y₁ y₂) y₂ := by
  obtain ⟨C,hC,hb⟩ := exists_local_decay l (m+1)
  have hn : Ioi (y₂/2) ∈ 𝓝 y₂ := Ioi_mem_nhds (by linarith)
  have hm : ∀ᶠ z in 𝓝 y₂, AEStronglyMeasurable
      (fun v => w v*realJet χ 0 l m T Δ y₁ z v) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hn] with z hz
    exact ((hw.mul (continuous_realJet χ l m hΔ hΔT hy₁ (by change y₂/2 < z at hz; linarith))).aestronglyMeasurable.restrict)
  have hb' : ∀ᵐ v : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ z ∈ Ioi (y₂/2),
      ‖w v*realJet χ 0 l (m+1) T Δ y₁ z v‖ ≤
        (K*(C/(y₁^l*(y₂/2)^(m+1))))*Real.exp (-v/2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv z hz
    rw [norm_mul]
    calc
      _ ≤ K*((C/(y₁^l*(y₂/2)^(m+1)))*Real.exp (-v/2)) :=
        mul_le_mul (hwb v) (hb χ T Δ y₁ (y₂/2) y₁ z v hΔ hΔT hy₁ (by positivity) le_rfl hz.le hv.le) (norm_nonneg _) hK
      _ = _ := by ring
  have hd : ∀ᵐ v : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ z ∈ Ioi (y₂/2),
      HasDerivAt (fun z => w v*realJet χ 0 l m T Δ y₁ z v)
        (w v*realJet χ 0 l (m+1) T Δ y₁ z v) z :=
    Eventually.of_forall (fun v z hz => (hasDerivAt_realJet_y2 χ 0 l m hΔ hΔT hy₁
      (by change y₂/2 < z at hz; linarith) v).const_mul _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (integrable_weightedJet χ l m hw hK hwb hΔ hΔT hy₁ hy₂)
    ((hw.mul (continuous_realJet χ l (m+1) hΔ hΔT hy₁ hy₂)).aestronglyMeasurable.restrict)
    hb' (CoshWeightedMixedJets.integrable_decay _) hd).2

lemma iteratedDeriv_weightedJet_y1 {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {w : ℝ → ℂ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K) (hwb : ∀ v, ‖w v‖ ≤ K)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv l (fun y₁ => weightedJet χ w 0 m T Δ y₁ y₂) y₁ = weightedJet χ w l m T Δ y₁ y₂ := by
  exact CoupledPlusInterior.iteratedDeriv_sequence (fun j z => weightedJet χ w j m T Δ z y₂)
    (fun j z hz => hasDerivAt_weightedJet_y1 χ j m hw hK hwb hΔ hΔT hz hy₂) l hy₁

lemma iteratedDeriv_weightedJet_mixed {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {w : ℝ → ℂ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K) (hwb : ∀ v, ‖w v‖ ≤ K)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ => weightedJet χ w 0 0 T Δ y₁ y₂) y₁) y₂ =
      weightedJet χ w l m T Δ y₁ y₂ := by
  have he : Set.EqOn (fun y₂ => iteratedDeriv l (fun y₁ => weightedJet χ w 0 0 T Δ y₁ y₂) y₁)
      (fun y₂ => weightedJet χ w l 0 T Δ y₁ y₂) (Ioi (0 : ℝ)) :=
    fun z hz => iteratedDeriv_weightedJet_y1 χ l 0 hw hK hwb hΔ hΔT hy₁ hz
  rw [he.iteratedDeriv_of_isOpen isOpen_Ioi m hy₂]
  exact CoupledPlusInterior.iteratedDeriv_sequence (fun j z => weightedJet χ w l j T Δ y₁ z)
    (fun j z hz => hasDerivAt_weightedJet_y2 χ l j hw hK hwb hΔ hΔT hy₁ hz) m hy₂

def weightedAmplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℝ → ℂ) (T Δ y₁ y₂ : ℝ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), w v*ShortCoshAmplitude.amplitude χ T Δ y₁ y₂ v

lemma weightedAmplitude_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℝ → ℂ)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    weightedAmplitude χ w T Δ y₁ y₂ = weightedJet χ w 0 0 T Δ y₁ y₂ := by
  unfold weightedAmplitude weightedJet
  apply integral_congr_ae
  filter_upwards [] with v
  rw [amplitude_eq_realJet χ hΔ hΔT hy₁ hy₂ v]

lemma iteratedDeriv_weightedAmplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {w : ℝ → ℂ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K) (hwb : ∀ v, ‖w v‖ ≤ K)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    iteratedDeriv m (fun y₂ => iteratedDeriv l (fun y₁ => weightedAmplitude χ w T Δ y₁ y₂) y₁) y₂ =
      weightedJet χ w l m T Δ y₁ y₂ := by
  have he : Set.EqOn (fun z => iteratedDeriv l (fun u => weightedAmplitude χ w T Δ u z) y₁)
      (fun z => iteratedDeriv l (fun u => weightedJet χ w 0 0 T Δ u z) y₁) (Ioi (0 : ℝ)) := by
    intro z hz
    exact (show Set.EqOn (fun u => weightedAmplitude χ w T Δ u z)
      (fun u => weightedJet χ w 0 0 T Δ u z) (Ioi (0 : ℝ)) from
      fun u hu => weightedAmplitude_eq χ w hΔ hΔT hu hz).iteratedDeriv_of_isOpen isOpen_Ioi l hy₁
  rw [he.iteratedDeriv_of_isOpen isOpen_Ioi m hy₂]
  exact iteratedDeriv_weightedJet_mixed χ l m hw hK hwb hΔ hΔT hy₁ hy₂

lemma normalized_mixed_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {w : ℝ → ℂ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K) (hwb : ∀ v, ‖w v‖ ≤ K)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
      (fun y₂ => iteratedDeriv l (fun y₁ => weightedAmplitude χ w T Δ y₁ y₂) y₁) y₂ =
      ∫ v in Ioi (0 : ℝ), w v*ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v := by
  rw [iteratedDeriv_weightedAmplitude χ l m hw hK hwb hΔ hΔT hy₁ hy₂, weightedJet, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [← scaled_realJet χ 0 l m T Δ v hy₁ hy₂]
  ring

lemma normalized_mixed_deriv_const {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (c : ℂ)
    {w : ℝ → ℂ} (hw : Continuous w) {K : ℝ} (hK : 0 ≤ K) (hwb : ∀ v, ‖w v‖ ≤ K)
    {T Δ y₁ y₂ : ℝ} (hΔ : 1 ≤ Δ) (hΔT : Δ ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
      (fun y₂ => iteratedDeriv l (fun y₁ => c*weightedAmplitude χ w T Δ y₁ y₂) y₁) y₂ =
      c*∫ v in Ioi (0 : ℝ), w v*ShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v := by
  simp only [iteratedDeriv_const_mul_field]
  rw [show (y₁ : ℂ)^l*(y₂ : ℂ)^m*(c*iteratedDeriv m
      (fun y₂ => iteratedDeriv l (fun y₁ => weightedAmplitude χ w T Δ y₁ y₂) y₁) y₂) =
    c*((y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
      (fun y₂ => iteratedDeriv l (fun y₁ => weightedAmplitude χ w T Δ y₁ y₂) y₁) y₂) by ring,
    normalized_mixed_deriv χ l m hw hK hwb hΔ hΔT hy₁ hy₂]

end DirichletWeylBound.ShortCoshWeightedJets
