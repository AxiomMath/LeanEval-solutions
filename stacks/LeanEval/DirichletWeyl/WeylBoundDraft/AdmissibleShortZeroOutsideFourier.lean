module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortZeroFourier

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory
namespace DirichletWeylBound.AdmissibleShortZeroOutsideFourier
open ZeroFrequencySpatialScale TriplePhaseFourier DyadicPoisson DyadicRescale NormalizedMinusEstimate
open scoped FourierTransform

lemma decay_le_one (m : Fin 3→ℝ) : decay m≤1 := by
  calc
    _ ≤ ∏i : Fin 3,(1:ℝ) := Finset.prod_le_prod₀ (fun i _=>by positivity) (fun i _=>by
      have h : (1+|m i|)⁻¹≤1 := (inv_le_one₀ (by positivity)).mpr (by linarith [abs_nonneg (m i)])
      exact pow_le_one₀ (by positivity) h)
    _ = _ := by simp

lemma large_scale (k : ℕ) {T Δ X : ℝ} (hT : 0<T) (_hΔ : 0≤Δ) (hDT : Δ≤T) (hX : T≤X) :
    Δ*T/X^(k+2)≤T^(-(k:ℝ)) := by
  have hX0 : 0<X := hT.trans_le hX
  calc
    _ ≤ T^2/T^(k+2) := div_le_div₀ (by positivity) (by nlinarith) (by positivity)
      (pow_le_pow_left₀ hT.le hX _)
    _ = _ := by
      rw [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,pow_add]
      field_simp

/-- Actual zero-coordinate PLUS decay above the physical shell, with arbitrary integer order. -/
theorem exists_plus_large (k : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ≤T → 0<Y₁ → 0<Y₂ → T≤X → (∃i,m i=0) →
      ‖𝓕 (AdmissibleShortSpatialIdentity.unit χ T Δ Y₁ Y₂ X) (frequency 1 m)‖≤C*T^(-(k:ℝ)) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortZeroUnitFourier.exists_plus_bound k
  refine ⟨C,hC,?_⟩
  intro q χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ hX hm
  have hD : 0≤Δ := by linarith
  have hT : 0<T := by linarith
  have hX0 : 0<X := hT.trans_le hX
  calc
    _ ≤ (C*Δ*T/X^(k+2))*decay m := hc χ T Δ Y₁ Y₂ X m hΔ hDT hY₁ hY₂ (hT.trans_le hX) hm
    _ ≤ C*Δ*T/X^(k+2) := mul_le_of_le_one_right (by positivity) (decay_le_one m)
    _ = C*(Δ*T/X^(k+2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (large_scale k hT hD hDT hX) hC.le

/-- The entire actual Fourier complement of the fixed shell, for either sign and every zero pattern. -/
theorem exists_bound (δ : ℝ) (hδ : 0<δ) (k : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d c : ℝ)(n : DyadicSeries.Scale)(m : Fin 3→ℝ),
      1≤T → T^δ≤Δ → Δ^2≤T → 0<d → 0<c → (∃i,m i=0) →
      (argumentScale n c<T/(16*Real.pi) ∨ 4*T<argumentScale n c) → ∀b : Bool,
      ‖𝓕 (AdmissibleShortDyadicWeight.weight χ T Δ d c n b) (frequency c m)‖≤
        C*Real.sqrt (volumeScale n)*T^(-(k:ℝ)) := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortZeroSupport.exists_plus_small δ k hδ
  obtain ⟨B,hB,hb⟩ := AdmissibleShortZeroSupport.exists_minus_outside δ k hδ
  obtain ⟨D,hD,hdc⟩ := exists_plus_large k
  refine ⟨A+B+D,by positivity,?_⟩
  intro q inst χ T Δ d c n m hT hΔ hDT hd hc hm hx b
  have hΔ1 : 1≤Δ := (Real.one_le_rpow hT hδ.le).trans hΔ
  have hDT' : Δ≤T := by nlinarith
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hY₁ : 0<firstScale q n := div_pos (scales_pos n 0) hq
  have hY₂ : 0<secondScale q d n := div_pos
    (mul_pos (mul_pos (sq_pos_of_pos hd) (scales_pos n 1)) (scales_pos n 2)) (sq_pos_of_pos hq)
  have hX : 0<argumentScale n c := div_pos (Real.sqrt_pos.mpr (volumeScale_pos n)) hc
  have hm' : ∃i,m i*scales n i/c=0 := by obtain ⟨i,hi⟩:=hm;exact ⟨i,by rw [hi,zero_mul,zero_div]⟩
  cases b
  · have hunit : ‖𝓕 (AdmissibleShortSpatialIdentity.unit χ T Δ (firstScale q n) (secondScale q d n) (argumentScale n c))
        (frequency 1 (fun i=>m i*scales n i/c))‖≤(A+B+D)*T^(-(k:ℝ)) := by
      rcases hx with hlo | hhi
      · exact (ha χ T Δ _ _ _ hT hΔ hDT hY₁ hY₂ hX hlo _).trans
          (mul_le_mul_of_nonneg_right (by linarith : A≤A+B+D) (by positivity))
      · exact (hdc χ T Δ _ _ _ _ hΔ1 hDT' hY₁ hY₂ (by linarith) hm').trans
          (mul_le_mul_of_nonneg_right (by linarith : D≤A+B+D) (by positivity))
    rw [AdmissibleShortSpatialIdentity.fourier_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (volumeScale_pos n))]
    exact (mul_le_mul_of_nonneg_left hunit (Real.sqrt_nonneg _)).trans_eq (by ring)
  · have hunit := (hb χ T Δ _ _ _ hT hΔ hDT hY₁ hY₂ hX hx
        (frequency 1 (fun i=>m i*scales n i/c))).trans
          (mul_le_mul_of_nonneg_right (by linarith : B≤A+B+D) (by positivity))
    rw [AdmissibleShortMinusSpatialIdentity.fourier_scale,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (volumeScale_pos n))]
    exact (mul_le_mul_of_nonneg_left hunit (Real.sqrt_nonneg _)).trans_eq (by ring)

end DirichletWeylBound.AdmissibleShortZeroOutsideFourier
