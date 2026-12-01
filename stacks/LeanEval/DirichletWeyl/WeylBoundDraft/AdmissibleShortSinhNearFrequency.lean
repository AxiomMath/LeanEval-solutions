module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearScale

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearFrequency
open Complex Real MeasureTheory Set Filter AdmissibleShortSinhPartition

/-- Genuine arbitrary spatial-frequency decay at each nonzero v, without changing the
short spectral amplitude or either sinh sign. -/
lemma exists_original_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ s X : ℝ) (m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → s^2=1 → 0<X → ∀ v : ℝ, v≠0 →
      (∃ i, 4*(X*|Real.sinh v|)≤|m i|) → ∀ L : ℝ, 0<L → L≤∑i,|m i| →
      ‖original χ T Δ Y₁ Y₂ s X m v‖≤C/L^n := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortSpatialUniformJets.exists_amplitude_bound n
  obtain ⟨D,hD,hd⟩ := OffstationaryIntegral.exists_bound n
  refine ⟨D*A,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ s X m hΔ hDT hY₁ hY₂ hs hX v hv hoff L hL hLm
  let σ : ℝ := if 0≤Real.sinh v then s else -s
  have hσ : σ^2=1 := by dsimp [σ];split <;> simpa using hs
  have hH : 0<X*|Real.sinh v| := mul_pos hX (abs_pos.mpr (Real.sinh_ne_zero.mpr hv))
  have heq : σ*(X*|Real.sinh v|)=s*(X*Real.sinh v) := by
    dsimp [σ]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring
  have hoff' : OffstationaryIntegral.Offstationary σ (X*|Real.sinh v|) m := by
    obtain ⟨i,hi⟩ := hoff
    exact ⟨i,Or.inr (Or.inr hi)⟩
  have hb := hd σ (X*|Real.sinh v|) 1 m hσ hH one_ne_zero hoff'
    (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)
    (AdmissibleShortSpatialAmplitude.smooth χ hΔ hDT hY₁ hY₂ v)
    (AdmissibleShortSpatialAmplitude.support_subset χ T Δ Y₁ Y₂ v)
    A hA.le (ha χ T Δ Y₁ Y₂ v hΔ hDT hY₁ hY₂)
  have he : TriplePhaseIntegral.integral σ (X*|Real.sinh v|) 1 m
      (AdmissibleShortSpatialAmplitude.amplitude χ T Δ Y₁ Y₂ v)=original χ T Δ Y₁ Y₂ s X m v := by
    unfold original TriplePhaseIntegral.integral
    rw [heq]
  rw [he,abs_one] at hb
  have hF : L≤OffstationaryIntegral.frequencyScale (X*|Real.sinh v|) m := by
    unfold OffstationaryIntegral.frequencyScale
    linarith
  have hF0 := OffstationaryIntegral.frequencyScale_pos hH m
  exact hb.trans (by
    have hp : (1/OffstationaryIntegral.frequencyScale (X*|Real.sinh v|) m)^n≤(1/L)^n := by
      gcongr
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by rw [div_pow];ring))

/-- Exact near cutoff localizes the original nonlinear sinh height; no linearization is assumed. -/
lemma height_bound {X R v : ℝ} (hX : 0<X) (hR : 0<R) (hv : nearCutoff X R v≠0) :
    X*|Real.sinh v|≤X*Real.sinh (2*R/X) := by
  have habs : |v|≤2*R/X := le_of_not_gt (fun h=>hv (nearCutoff_zero hX hR h))
  have hs : |Real.sinh v|=Real.sinh |v| := by
    by_cases h : 0≤v
    · rw [abs_of_nonneg h,abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
    · rw [abs_of_neg (lt_of_not_ge h),Real.sinh_neg,abs_of_neg (Real.sinh_neg_iff.mpr (lt_of_not_ge h))]
  rw [hs]
  exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr habs) hX.le
/-- The literal nearzero transform has arbitrary decay above its actual nonlinear
frequency scale. The radius and spatial height remain explicit, including transitions. -/
theorem exists_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X R L : ℝ) (m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X → 0<R → 0<L → L≤∑i,|m i| →
      (∃ i,4*(X*Real.sinh (2*R/X))≤|m i|) →
      ‖unitNear χ T Δ Y₁ Y₂ X R m‖≤C*Δ*T*R/X/L^n := by
  obtain ⟨A,hA,ha⟩ := exists_original_bound n
  let K : ℝ := (∫v : ℝ,‖ShortSmallCutoff.cutoff v‖)+1
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨A*K/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X R L m hΔ hDT hY₁ hY₂ hX hR hL hLm hoff
  have hc : Integrable (fun v : ℝ=>‖ShortSmallCutoff.cutoff v‖) :=
    (ShortSmallCutoff.smooth.continuous.integrable_of_hasCompactSupport ShortSmallCutoff.compact).norm
  have hi : Integrable (fun v : ℝ=>‖nearCutoff X R v‖) := by
    simpa only [nearCutoff,mul_div_assoc,div_mul_eq_mul_div] using hc.comp_mul_left' (div_pos hX hR).ne'
  have hb : ∀ᵐ v : ℝ,‖near χ T Δ Y₁ Y₂ 1 X R m v+near χ T Δ Y₁ Y₂ (-1) X R m v‖≤
      (2*A/L^n)*‖nearCutoff X R v‖ := by
    filter_upwards [volume.ae_ne (0:ℝ)] with v hv
    by_cases hz : nearCutoff X R v=0
    · simp [near,hz]
    have hoff' : ∃i,4*(X*|Real.sinh v|)≤|m i| := by
      obtain ⟨i,hi⟩ := hoff
      exact ⟨i,(mul_le_mul_of_nonneg_left (height_bound hX hR hz) (by norm_num : (0:ℝ)≤4)).trans hi⟩
    apply (norm_add_le _ _).trans
    simp only [near,norm_mul]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (ha χ T Δ Y₁ Y₂ 1 X m hΔ hDT hY₁ hY₂ (by norm_num) hX v hv hoff' L hL hLm) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (ha χ T Δ Y₁ Y₂ (-1) X m hΔ hDT hY₁ hY₂ (by norm_num) hX v hv hoff' L hL hLm) (norm_nonneg _))).trans_eq (by ring)
  have hh := norm_integral_le_of_norm_le (hi.const_mul (2*A/L^n)) hb
  rw [integral_const_mul] at hh
  have he : (∫v : ℝ,‖nearCutoff X R v‖)=(R/X)*(∫v : ℝ,‖ShortSmallCutoff.cutoff v‖) := by
    simp only [nearCutoff,show ∀v : ℝ,X*v/R=(X/R)*v from fun v=>by ring]
    have h := Measure.integral_comp_mul_left (fun v : ℝ=>‖ShortSmallCutoff.cutoff v‖) (X/R)
    simpa only [abs_of_pos (inv_pos.mpr (div_pos hX hR)),smul_eq_mul,inv_div,abs_of_pos (div_pos hR hX)] using h
  rw [he] at hh
  have hmass : (∫v : ℝ,‖ShortSmallCutoff.cutoff v‖)≤K := by dsimp [K];linarith
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (div_pos hR hX).le) (by positivity))
  rw [unitNear,norm_mul]
  have hD : 0<Δ := by linarith
  have hT : 0<T := by linarith
  have hn : ‖(Δ:ℂ)*(T:ℂ)/(2*Real.pi:ℂ)‖=Δ*T/(2*Real.pi) := by
    simp [Complex.norm_real,abs_of_pos hD,abs_of_pos hT,abs_of_pos Real.pi_pos]
  rw [hn]
  exact (mul_le_mul_of_nonneg_left hh' (by positivity : 0≤Δ*T/(2*Real.pi))).trans_eq (by ring)
/-- Arbitrary decay above O(R) for the original low-r transform; constants are uniform
in q,T,Delta,X,R and no support gap is asserted. -/
theorem exists_low_radius_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ Y₁ Y₂ X R L : ℝ) (m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → 0<X → 0<R → R≤X → 0<L → L≤∑i,|m i| →
      (∃i,8*Real.cosh 3*R≤|m i|) →
      ‖unitNear χ T Δ Y₁ Y₂ X R m‖≤C*Δ*T*R/X/L^n := by
  obtain ⟨C,hC,hb⟩ := exists_bound n
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ X R L m hΔ hDT hY₁ hY₂ hX hR hRX hL hLm hoff
  obtain ⟨i,hi⟩ := hoff
  exact hb χ T Δ Y₁ Y₂ X R L m hΔ hDT hY₁ hY₂ hX hR hL hLm
    ⟨i,(SinhNearScale.threshold_bound hX hR hRX).trans hi⟩
end DirichletWeylBound.AdmissibleShortSinhNearFrequency
