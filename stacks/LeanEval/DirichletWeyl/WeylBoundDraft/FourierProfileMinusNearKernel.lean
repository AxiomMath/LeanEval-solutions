module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileMinusKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourierProfileMinusNearKernel
open Complex Real Set MeasureTheory Filter CoupledPoissonWeight
open FourierProfileGeometry RescaledFourierProfile FourierProfileMinusKernel
open scoped ContDiff Topology

lemma exists_rescaled_small_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ X w : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < X → X ≤ 2 → (1/2:ℝ) ≤ w → w ≤ b →
      ‖iteratedFDeriv ℝ k (fun w => CoupledMinusDecay.transform χ T y₁ y₂ (X*w)) w‖ ≤
        C*X^(1-2*δ)*T^(1+2*δ)*(derivativeScale T X)^k := by
  obtain ⟨C,hC,hbound⟩ := SmallArgumentMinusMixedJets.exists_mixed_derivative_bound
    hδ hδ' k 0 0
  refine ⟨C*Real.exp (2*b)*b^(1-2*δ)*b^k/(1/2:ℝ)^k,by positivity,?_⟩
  intro q χ T y₁ y₂ X w hT hy₁ hy₂ hX hX2 haw hwb
  have hw : 0 < w := by linarith
  have hT0 : 0 < T := by linarith
  have hscale : 0 ≤ derivativeScale T X := by dsimp [derivativeScale]; positivity
  have hb0 : 0 < b := by linarith
  have hx : 0 < X*w := mul_pos hX hw
  have hxup : X*w ≤ 2*b := mul_le_mul hX2 hwb hw.le (by norm_num)
  have hh := hbound χ T y₁ y₂ (X*w) hT hy₁ hy₂ hx
  simp only [pow_zero,mul_one,iteratedDeriv_zero] at hh
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    RescaledMinusJets.iteratedDeriv_dilate (contDiffOn_transform χ hT hy₁ hy₂) hX hw,
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hX k)]
  have hp : T+X*w ≤ b*derivativeScale T X := by
    have hXT : X ≤ X*T := by nlinarith
    dsimp [derivativeScale]
    nlinarith
  have hh2 : (X^k*‖iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) (X*w)‖)*(1/2:ℝ)^k ≤
      C*Real.exp (2*b)*b^(1-2*δ)*b^k*X^(1-2*δ)*T^(1+2*δ)*(derivativeScale T X)^k := by
    calc
      _ = (X*(1/2))^k*‖iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) (X*w)‖ := by ring
      _ ≤ (X*w)^k*‖iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) (X*w)‖ := by gcongr
      _ ≤ C*Real.exp |X*w| *(X*w)^(1-2*δ)*T^(1+2*δ)*(T+X*w)^k := hh
      _ ≤ C*Real.exp (2*b)*(X*b)^(1-2*δ)*T^(1+2*δ)*(b*derivativeScale T X)^k := by
        rw [abs_of_pos hx]
        gcongr
        linarith
      _ = _ := by rw [Real.mul_rpow hX.le hb0.le,mul_pow]; ring
  have hh3 := (le_div_iff₀ (by positivity : 0 < (1/2:ℝ)^k)).mpr hh2
  exact hh3.trans_eq (by ring)

/-- All X retain the arbitrary interior small-argument gain, with explicit T and decay. -/
lemma exists_rescaled_transform_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2)
    (k : ℕ) {b A : ℝ} (hb : 1 ≤ b) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ X w : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < X → (1/2:ℝ) ≤ w → w ≤ b →
      ‖iteratedFDeriv ℝ k (fun w => CoupledMinusDecay.transform χ T y₁ y₂ (X*w)) w‖ ≤
        C*X^(1-2*δ)*T^3*(derivativeScale T X)^k*decay A T X := by
  obtain ⟨C,hC,hlarge⟩ := exists_rescaled_large_bound k hA
  obtain ⟨D,hD,hsmall⟩ := exists_rescaled_small_bound hδ hδ' k hb
  refine ⟨C+D/(2:ℝ)^(-A),by positivity,?_⟩
  intro q χ T y₁ y₂ X w hT hy₁ hy₂ hX hw hwb
  have hT0 : 0 < T := by linarith
  have hdec := (decay_pos A hT0 hX).le
  have hscale : 0 ≤ derivativeScale T X := by dsimp [derivativeScale]; positivity
  by_cases hx : 2 ≤ X
  · have hp : 1 ≤ X^(1-2*δ) := Real.one_le_rpow (by linarith) (by linarith)
    apply (hlarge χ T y₁ y₂ X w hT hy₁ hy₂ hx hw).trans
    have hconst : C ≤ (C+D/(2:ℝ)^(-A))*X^(1-2*δ) := by
      calc
        _ ≤ C+D/(2:ℝ)^(-A) := le_add_of_nonneg_right (by positivity)
        _ = (C+D/(2:ℝ)^(-A))*1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
    gcongr
  · have ht : T^(1+2*δ) ≤ T^3 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num; linarith)
    have hd : (2:ℝ)^(-A) ≤ decay A T X := by
      unfold decay
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      have : X/(2*T) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    calc
      _ ≤ D*X^(1-2*δ)*T^(1+2*δ)*(derivativeScale T X)^k := hsmall χ T y₁ y₂ X w hT hy₁ hy₂ hX (by linarith) hw hwb
      _ ≤ D*X^(1-2*δ)*T^3*(derivativeScale T X)^k := by gcongr
      _ = (D/(2:ℝ)^(-A))*X^(1-2*δ)*T^3*(derivativeScale T X)^k*(2:ℝ)^(-A) := by field_simp
      _ ≤ (D/(2:ℝ)^(-A))*X^(1-2*δ)*T^3*(derivativeScale T X)^k*decay A T X := by gcongr
      _ ≤ _ := by gcongr; linarith

/-- Actual four-dimensional modulus jets are controlled by the true coupled-minus x derivatives. -/
theorem exists_family_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (N : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
      1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ u ∈ spatialBox, ∀ j ≤ N, ∀ z ∈ FourierProfileGeometry.box,
      ‖iteratedFDeriv ℝ j (family χ T Y₁ Y₂ X u) z‖ ≤ C*X^(1-2*δ)*T^3*(derivativeScale T X)^j*decay A T X := by
  obtain ⟨B,hB,hb⟩ := CompactJetBounds.exists_jet_bound RescaledMinusJets.contDiff_bessel compact_spatialBox 0
  obtain ⟨D,hD,hd⟩ := CompactJetBounds.exists_jet_bound contDiff_reciprocal compact_box N
  obtain ⟨E,hE,he⟩ := DyadicRescale.exists_profile_derivative_bound 0
  choose C hC hc using (fun k => exists_rescaled_transform_bound hδ hδ' k (b := 2*B) (by linarith) hA)
  let W : ℝ := 1+∑ i ∈ Finset.range (N+1), C i
  have hW : 0 < W := by
    have hsum := Finset.sum_nonneg (s := Finset.range (N+1)) (fun i _ => (hC i).le)
    dsimp [W]; linarith
  have hCW (i : ℕ) (hi : i ≤ N) : C i ≤ W := by
    have h := Finset.single_le_sum (f := C) (fun j _ => (hC j).le) (show i ∈ Finset.range (N+1) from Finset.mem_range.mpr (by omega))
    dsimp [W]
    linarith
  refine ⟨E*(N.factorial : ℝ)*W*(B*D)^N,by positivity,?_⟩
  intro q χ T Y₁ Y₂ X hT hY₁ hY₂ hX u hu j hj z hz
  have hbu0 : 0 < RescaledMinusJets.bessel u := lt_of_lt_of_le zero_lt_one (RescaledMinusJets.bessel_lower u)
  have hbu : RescaledMinusJets.bessel u ≤ B := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_pos hbu0] using hb 0 le_rfl u hu
  let f : FourSpace → ℝ := fun z => RescaledMinusJets.bessel u*reciprocal z
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul contDiff_reciprocal
  have hfpos : ∀ z, 0 < f z := fun z => mul_pos hbu0 (reciprocal_pos z)
  have hfrange : f z ∈ Icc (1/2 : ℝ) (2*B) := by
    have hr := reciprocal_mem hz
    dsimp [f]
    constructor
    · nlinarith [hr.1,mul_nonneg (sub_nonneg.mpr (RescaledMinusJets.bessel_lower u)) (reciprocal_pos z).le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hbu) (reciprocal_pos z).le,
        mul_le_mul_of_nonneg_left hr.2 (by linarith : 0 ≤ B)]
  have hTX : 1 ≤ derivativeScale T X := by dsimp [derivativeScale]; nlinarith
  have hdec := (decay_pos A (by linarith : 0 < T) hX).le
  have hBD : 1 ≤ B*D := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hD)]
  have hy₁ := mul_pos hY₁ (RescaledMinusJets.first_pos u)
  have hy₂ := mul_pos hY₂ (RescaledMinusJets.second_pos u)
  have hcomp := norm_iteratedFDeriv_comp_le'
    (f := f) (g := fun w => CoupledMinusDecay.transform χ T (Y₁*RescaledMinusJets.first u) (Y₂*RescaledMinusJets.second u) (X*w))
    (n := j) (N := ∞) (t := Ioi 0) (by rintro _ ⟨v,rfl⟩; exact hfpos v)
    isOpen_Ioi.uniqueDiffOn (contDiffOn_rescaled_transform χ hT hy₁ hy₂ hX) hf (by simp) z
    (C := W*X^(1-2*δ)*T^3*decay A T X*(derivativeScale T X)^j) (D := B*D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hfpos z)]
      exact (hc i χ T _ _ X (f z) hT hy₁ hy₂ hX hfrange.1 hfrange.2).trans (by
        calc
          _ = C i*X^(1-2*δ)*T^3*decay A T X*(derivativeScale T X)^i := by ring
          _ ≤ _ := by gcongr; exact hCW i (hi.trans hj)))
    (fun i hi hij => by
      dsimp only [f]
      rw [show (fun z => RescaledMinusJets.bessel u*reciprocal z) =
        (fun z => RescaledMinusJets.bessel u • reciprocal z) by rfl,
        iteratedFDeriv_const_smul_apply' (contDiff_reciprocal.contDiffAt.of_le (by simp)),
        norm_smul,Real.norm_eq_abs,abs_of_pos hbu0]
      calc
        _ ≤ B*D := mul_le_mul hbu (hd i (hij.trans hj) z hz) (norm_nonneg _) (by linarith)
        _ = (B*D)^1 := by simp
        _ ≤ _ := pow_le_pow_right₀ (by nlinarith) hi)
  have hprofile : ‖(DyadicRescale.profile u : ℂ)‖ ≤ E := by
    simpa only [norm_iteratedFDeriv_zero,Complex.norm_real] using he u
  rw [family_eq]
  change ‖iteratedFDeriv ℝ j (fun z => (DyadicRescale.profile u : ℂ) •
    CoupledMinusDecay.transform χ T (Y₁*RescaledMinusJets.first u) (Y₂*RescaledMinusJets.second u) (X*f z)) z‖ ≤ _
  have hgc : ContDiff ℝ ∞ (fun z => CoupledMinusDecay.transform χ T
      (Y₁*RescaledMinusJets.first u) (Y₂*RescaledMinusJets.second u) (X*f z)) :=
    (contDiffOn_rescaled_transform χ hT hy₁ hy₂ hX).comp_contDiff hf hfpos
  rw [iteratedFDeriv_const_smul_apply' (hgc.contDiffAt.of_le (by simp)),norm_smul]
  calc
    _ ≤ E*((j.factorial : ℝ)*(W*X^(1-2*δ)*T^3*decay A T X*(derivativeScale T X)^j)*(B*D)^j) :=
      mul_le_mul hprofile hcomp (norm_nonneg _) (by positivity)
    _ = E*(j.factorial : ℝ)*W*(B*D)^j*X^(1-2*δ)*T^3*(derivativeScale T X)^j*decay A T X := by ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.FourierProfileMinusNearKernel
