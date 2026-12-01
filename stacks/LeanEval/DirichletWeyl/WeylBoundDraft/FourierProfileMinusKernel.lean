module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MinusFourierEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledMinusFourierProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourierProfileMinusKernel
open Complex Real Set MeasureTheory Filter CoupledPoissonWeight
open FourierProfileGeometry RescaledFourierProfile
open scoped ContDiff Topology

lemma contDiff_unitKernel {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ X : ℝ}
    (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X) :
    ContDiff ℝ ∞ (RescaledMinusJets.unitKernel χ T Y₁ Y₂ X) := by
  by_cases hx : X < 1
  · exact RescaledSmallMinusJets.contDiff_unitKernel χ hT hY₁ hY₂ hX hx
  · exact RescaledMinusJets.contDiff_unitKernel χ hT hY₁ hY₂ (by linarith)

lemma contDiffOn_transform {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    ContDiffOn ℝ ∞ (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  have h := BesselTransformSmooth.contDiffOn_sequence
    (fun k x => iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) x)
    (fun k x hx => by
      simpa only [iteratedDeriv_zero] using
        SmallArgumentMinusMixedJets.hasDerivAt_mixed_transform χ k 0 0
          (δ := 1/4) (by norm_num) (by norm_num) hT hy₁ hy₂ hx) n 0
  simpa only [iteratedDeriv_zero] using h

lemma contDiffOn_rescaled_transform {q : ℕ} (χ : DirichletCharacter ℂ q) {T y₁ y₂ X : ℝ}
    (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hX : 0 < X) :
    ContDiffOn ℝ ∞ (fun x => CoupledMinusDecay.transform χ T y₁ y₂ (X*x)) (Ioi 0) :=
  (contDiffOn_transform χ hT hy₁ hy₂).comp
    (contDiff_const.mul contDiff_id).contDiffOn (fun _ hx => mul_pos hX hx)

lemma exists_rescaled_large_bound (k : ℕ) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ X w : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 2 ≤ X → (1/2:ℝ) ≤ w →
      ‖iteratedFDeriv ℝ k (fun w => CoupledMinusDecay.transform χ T y₁ y₂ (X*w)) w‖ ≤
        C*T^3*(derivativeScale T X)^k*decay A T X := by
  obtain ⟨C,hC,hb⟩ := CoupledMinusDerivative.exists_mixed_derivative_decay k 0 0 A hA
  refine ⟨C,hC,?_⟩
  intro q χ T y₁ y₂ X w hT hy₁ hy₂ hX hw
  have hX0 : 0 < X := by linarith
  have hw0 : 0 < w := by linarith
  have hT0 : 0 < T := by linarith
  have hscale : 0 ≤ derivativeScale T X := by dsimp [derivativeScale]; positivity
  have hx : 1 ≤ X*w := by nlinarith
  have hh := hb q χ T (X*w) y₁ y₂ hT hx hy₁ hy₂
  simp only [pow_zero,one_mul,iteratedDeriv_zero] at hh
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    RescaledMinusJets.iteratedDeriv_dilate (contDiffOn_transform χ hT hy₁ hy₂) hX0 hw0,
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hX0 k)]
  have hd : (1+X*w/T)^(-A) ≤ decay A T X := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    apply add_le_add_right
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ hT0.le
    nlinarith
  calc
    _ ≤ X^k*(C*T^(k+3)*(1+X*w/T)^(-A)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = C*T^3*(X*T)^k*(1+X*w/T)^(-A) := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := by
      have hs : X*T ≤ derivativeScale T X := by dsimp [derivativeScale]; linarith
      gcongr

lemma exists_rescaled_small_bound (k : ℕ) {b A : ℝ} (hb : 1 ≤ b) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ X w : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < X → X ≤ 2 → (1/2:ℝ) ≤ w → w ≤ b →
      ‖iteratedFDeriv ℝ k (fun w => CoupledMinusDecay.transform χ T y₁ y₂ (X*w)) w‖ ≤
        C*T^3*(derivativeScale T X)^k*decay A T X := by
  obtain ⟨C,hC,hbound⟩ := SmallArgumentMinusMixedJets.exists_mixed_derivative_bound
    (δ := 1/4) (by norm_num) (by norm_num) k 0 0
  refine ⟨C*Real.exp (2*b)*(2*b)^(1/2:ℝ)*b^k/(1/2:ℝ)^k/(2:ℝ)^(-A),by positivity,?_⟩
  intro q χ T y₁ y₂ X w hT hy₁ hy₂ hX hX2 haw hwb
  have hw : 0 < w := by linarith
  have hT0 : 0 < T := by linarith
  have hscale : 0 ≤ derivativeScale T X := by dsimp [derivativeScale]; positivity
  have hb0 : 0 < b := by linarith
  have hx : 0 < X*w := mul_pos hX hw
  have hxup : X*w ≤ 2*b := mul_le_mul hX2 hwb hw.le (by norm_num)
  have hh := hbound χ T y₁ y₂ (X*w) hT hy₁ hy₂ hx
  norm_num only [pow_zero,mul_one,iteratedDeriv_zero,show (1-2*(1/4):ℝ)=1/2 by norm_num,
    show (1+2*(1/4):ℝ)=3/2 by norm_num] at hh
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    RescaledMinusJets.iteratedDeriv_dilate (contDiffOn_transform χ hT hy₁ hy₂) hX hw,
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hX k)]
  have hp : T+X*w ≤ b*derivativeScale T X := by
    have hXT : X ≤ X*T := by nlinarith
    dsimp [derivativeScale]
    nlinarith
  have ht : T^(3/2:ℝ) ≤ T^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hh2 : (X^k*‖iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) (X*w)‖)*(1/2:ℝ)^k ≤
      C*Real.exp (2*b)*(2*b)^(1/2:ℝ)*b^k*T^3*(derivativeScale T X)^k := by
    calc
      _ = (X*(1/2))^k*‖iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) (X*w)‖ := by rw [mul_pow]; ring
      _ ≤ (X*w)^k*‖iteratedDeriv k (fun x => CoupledMinusDecay.transform χ T y₁ y₂ x) (X*w)‖ := by gcongr
      _ ≤ C*Real.exp |X*w| *(X*w)^(1/2:ℝ)*T^(3/2:ℝ)*(T+X*w)^k := hh
      _ ≤ C*Real.exp (2*b)*(2*b)^(1/2:ℝ)*T^3*(b*derivativeScale T X)^k := by
        rw [abs_of_pos hx]
        gcongr
      _ = _ := by rw [mul_pow]; ring
  have hh3 := (le_div_iff₀ (by positivity : 0 < (1/2:ℝ)^k)).mpr hh2
  have hd : (2:ℝ)^(-A) ≤ decay A T X := by
    unfold decay
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have : X/(2*T) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  calc
    _ ≤ C*Real.exp (2*b)*(2*b)^(1/2:ℝ)*b^k*T^3*(derivativeScale T X)^k/(1/2:ℝ)^k := hh3
    _ = (C*Real.exp (2*b)*(2*b)^(1/2:ℝ)*b^k/(1/2:ℝ)^k/(2:ℝ)^(-A))*T^3*(derivativeScale T X)^k*(2:ℝ)^(-A) := by
      field_simp
    _ ≤ _ := by gcongr

/-- A single genuine modulus-jet estimate covers arbitrarily small and large X. -/
lemma exists_rescaled_transform_bound (k : ℕ) {b A : ℝ} (hb : 1 ≤ b) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ X w : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < X → (1/2:ℝ) ≤ w → w ≤ b →
      ‖iteratedFDeriv ℝ k (fun w => CoupledMinusDecay.transform χ T y₁ y₂ (X*w)) w‖ ≤
        C*T^3*(derivativeScale T X)^k*decay A T X := by
  obtain ⟨C,hC,hlarge⟩ := exists_rescaled_large_bound k hA
  obtain ⟨D,hD,hsmall⟩ := exists_rescaled_small_bound k hb hA
  refine ⟨C+D,by positivity,?_⟩
  intro q χ T y₁ y₂ X w hT hy₁ hy₂ hX hw hwb
  have hdec := (decay_pos A (by linarith : 0 < T) hX).le
  have hscale : 0 ≤ derivativeScale T X := by dsimp [derivativeScale]; positivity
  by_cases hx : 2 ≤ X
  · exact (hlarge χ T y₁ y₂ X w hT hy₁ hy₂ hx hw).trans (by gcongr; linarith)
  · exact (hsmall χ T y₁ y₂ X w hT hy₁ hy₂ hX (by linarith) hw hwb).trans (by gcongr; linarith)

def family {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (u : Space) (z : FourSpace) : ℂ :=
  RescaledMinusJets.unitKernel χ T Y₁ Y₂ (X*reciprocal z) u

lemma family_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (u : Space) :
    family χ T Y₁ Y₂ X u = fun z => (DyadicRescale.profile u : ℂ)*
      CoupledMinusDecay.transform χ T (Y₁*RescaledMinusJets.first u) (Y₂*RescaledMinusJets.second u)
        (X*(RescaledMinusJets.bessel u*reciprocal z)) := by
  funext z
  rw [family,RescaledMinusJets.unitKernel_eq_extended,RescaledMinusJets.extendedKernel]
  congr 2
  ring

lemma contDiff_family {q : ℕ} (χ : DirichletCharacter ℂ q) {T Y₁ Y₂ X : ℝ}
    (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X)
    (u : Space) : ContDiff ℝ ∞ (family χ T Y₁ Y₂ X u) := by
  rw [family_eq]
  apply contDiff_const.mul
  exact (contDiffOn_rescaled_transform χ hT
    (mul_pos hY₁ (RescaledMinusJets.first_pos u)) (mul_pos hY₂ (RescaledMinusJets.second_pos u)) hX).comp_contDiff
      (contDiff_const.mul contDiff_reciprocal)
      (fun z => mul_pos (lt_of_lt_of_le zero_lt_one (RescaledMinusJets.bessel_lower u)) (reciprocal_pos z))

lemma family_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) {u : Space}
    (hu : DyadicRescale.profile u = 0) : family χ T Y₁ Y₂ X u = 0 := by
  funext z
  simp only [family,RescaledMinusJets.unitKernel,hu,Complex.ofReal_zero,zero_mul,Pi.zero_apply]

/-- Actual four-dimensional modulus jets are controlled by the true coupled-minus x derivatives. -/
theorem exists_family_jet_bound (N : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
      1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ u ∈ spatialBox, ∀ j ≤ N, ∀ z ∈ FourierProfileGeometry.box,
      ‖iteratedFDeriv ℝ j (family χ T Y₁ Y₂ X u) z‖ ≤ C*T^3*(derivativeScale T X)^j*decay A T X := by
  obtain ⟨B,hB,hb⟩ := CompactJetBounds.exists_jet_bound RescaledMinusJets.contDiff_bessel compact_spatialBox 0
  obtain ⟨D,hD,hd⟩ := CompactJetBounds.exists_jet_bound contDiff_reciprocal compact_box N
  obtain ⟨E,hE,he⟩ := DyadicRescale.exists_profile_derivative_bound 0
  choose C hC hc using (fun k => exists_rescaled_transform_bound k (b := 2*B) (by linarith) hA)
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
    (C := W*T^3*decay A T X*(derivativeScale T X)^j) (D := B*D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hfpos z)]
      exact (hc i χ T _ _ X (f z) hT hy₁ hy₂ hX hfrange.1 hfrange.2).trans (by
        calc
          _ = C i*T^3*decay A T X*(derivativeScale T X)^i := by ring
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
    _ ≤ E*((j.factorial : ℝ)*(W*T^3*decay A T X*(derivativeScale T X)^j)*(B*D)^j) :=
      mul_le_mul hprofile hcomp (norm_nonneg _) (by positivity)
    _ = E*(j.factorial : ℝ)*W*(B*D)^j*T^3*(derivativeScale T X)^j*decay A T X := by ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.FourierProfileMinusKernel
