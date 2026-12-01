module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourierProfileGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.RescaledPlusJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourierProfilePlusKernel
open Complex Real Set MeasureTheory Filter CoupledPoissonWeight
open FourierProfileGeometry RescaledFourierProfile
open scoped ContDiff Topology

lemma contDiffOn_transform {q : ℕ} (χ : DirichletCharacter ℂ q) {δ T y₁ y₂ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    ContDiffOn ℝ ∞ (fun x => CoupledPlusInterior.transform χ T y₁ y₂ x) (Ioi 0) := by
  rw [contDiffOn_infty]
  intro n
  have h := BesselTransformSmooth.contDiffOn_sequence
    (fun k x => iteratedDeriv k (fun x => CoupledPlusInterior.transform χ T y₁ y₂ x) x)
    (fun k x hx => by
      simpa only [iteratedDeriv_zero] using
        CoupledPlusMixedJets.hasDerivAt_mixed_transform χ k 0 0 hδ hδ' hT hy₁ hy₂ hx) n 0
  simpa only [iteratedDeriv_zero] using h

lemma contDiffOn_rescaled_transform {q : ℕ} (χ : DirichletCharacter ℂ q) {δ T y₁ y₂ X : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hX : 0 < X) :
    ContDiffOn ℝ ∞ (fun x => CoupledPlusInterior.transform χ T y₁ y₂ (X*x)) (Ioi 0) :=
  (contDiffOn_transform χ hδ hδ' hT hy₁ hy₂).comp
    (contDiff_const.mul contDiff_id).contDiffOn (fun _ hx => mul_pos hX hx)

/-- Genuine scalar derivative bounds after rescaling, uniform on a fixed positive interval. -/
lemma exists_rescaled_transform_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (k : ℕ)
    {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ X w : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < X → a ≤ w → w ≤ b →
      ‖iteratedFDeriv ℝ k (fun w => CoupledPlusInterior.transform χ T y₁ y₂ (X*w)) w‖ ≤
        C*X^(1-2*δ)*T^(1+2*δ)*(T+X)^k := by
  obtain ⟨C,hC,hbound⟩ := CoupledPlusMixedJets.exists_mixed_derivative_bound hδ hδ' k 0 0
  refine ⟨C*b^(1-2*δ)*b^k/a^k,by positivity,?_⟩
  intro q χ T y₁ y₂ X w hT hy₁ hy₂ hX haw hwb
  have hw : 0 < w := ha.trans_le haw
  have hT0 : 0 < T := by linarith
  have hb0 : 0 < b := by linarith
  have hh := hbound χ T y₁ y₂ (X*w) hT hy₁ hy₂ (mul_pos hX hw)
  simp only [pow_zero,mul_one,iteratedDeriv_zero] at hh
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    RescaledMinusJets.iteratedDeriv_dilate (contDiffOn_transform χ hδ hδ' hT hy₁ hy₂) hX hw,
    norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hX k)]
  have hp : T+X*w ≤ b*(T+X) := by nlinarith
  have hh2 : (X^k*‖iteratedDeriv k (fun x => CoupledPlusInterior.transform χ T y₁ y₂ x) (X*w)‖)*a^k ≤
      C*b^(1-2*δ)*b^k*X^(1-2*δ)*T^(1+2*δ)*(T+X)^k := by
    calc
      _ = (X*a)^k*‖iteratedDeriv k (fun x => CoupledPlusInterior.transform χ T y₁ y₂ x) (X*w)‖ := by ring
      _ ≤ (X*w)^k*‖iteratedDeriv k (fun x => CoupledPlusInterior.transform χ T y₁ y₂ x) (X*w)‖ := by gcongr
      _ ≤ C*(X*w)^(1-2*δ)*T^(1+2*δ)*(T+X*w)^k := hh
      _ ≤ C*(X*b)^(1-2*δ)*T^(1+2*δ)*(b*(T+X))^k := by
        gcongr
        · linarith
      _ = _ := by rw [Real.mul_rpow hX.le hb0.le,mul_pow]; ring
  have hh3 := (le_div_iff₀ (pow_pos ha k)).mpr hh2
  exact hh3.trans_eq (by ring)

def family {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (u : Space) (z : FourSpace) : ℂ :=
  RescaledPlusJets.unitKernel χ T Y₁ Y₂ (X*reciprocal z) u

lemma family_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) (u : Space) :
    family χ T Y₁ Y₂ X u = fun z => (DyadicRescale.profile u : ℂ)*
      CoupledPlusInterior.transform χ T (Y₁*RescaledMinusJets.first u) (Y₂*RescaledMinusJets.second u)
        (X*(RescaledMinusJets.bessel u*reciprocal z)) := by
  funext z
  rw [family,RescaledPlusJets.unitKernel_eq_extended,RescaledPlusJets.extendedKernel]
  congr 2
  ring

lemma contDiff_family {q : ℕ} (χ : DirichletCharacter ℂ q) {δ T Y₁ Y₂ X : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hT : 1 ≤ T) (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (hX : 0 < X)
    (u : Space) : ContDiff ℝ ∞ (family χ T Y₁ Y₂ X u) := by
  rw [family_eq]
  apply contDiff_const.mul
  exact (contDiffOn_rescaled_transform χ hδ hδ' hT
    (mul_pos hY₁ (RescaledMinusJets.first_pos u)) (mul_pos hY₂ (RescaledMinusJets.second_pos u)) hX).comp_contDiff
      (contDiff_const.mul contDiff_reciprocal)
      (fun z => mul_pos (lt_of_lt_of_le zero_lt_one (RescaledMinusJets.bessel_lower u)) (reciprocal_pos z))

lemma family_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ) {u : Space}
    (hu : DyadicRescale.profile u = 0) : family χ T Y₁ Y₂ X u = 0 := by
  funext z
  simp only [family,RescaledPlusJets.unitKernel,hu,Complex.ofReal_zero,zero_mul,Pi.zero_apply]

/-- Actual four-dimensional modulus jets are controlled by the true coupled-plus x derivatives. -/
theorem exists_family_jet_bound {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Y₁ Y₂ X : ℝ),
      1 ≤ T → 0 < Y₁ → 0 < Y₂ → 0 < X → ∀ u ∈ spatialBox, ∀ j ≤ N, ∀ z ∈ FourierProfileGeometry.box,
      ‖iteratedFDeriv ℝ j (family χ T Y₁ Y₂ X u) z‖ ≤ C*X^(1-2*δ)*T^(1+2*δ)*(T+X)^j := by
  obtain ⟨B,hB,hb⟩ := CompactJetBounds.exists_jet_bound RescaledMinusJets.contDiff_bessel compact_spatialBox 0
  obtain ⟨D,hD,hd⟩ := CompactJetBounds.exists_jet_bound contDiff_reciprocal compact_box N
  obtain ⟨E,hE,he⟩ := DyadicRescale.exists_profile_derivative_bound 0
  choose C hC hc using (fun k => exists_rescaled_transform_bound hδ hδ' k (a := 1/2) (by norm_num) (b := 2*B) (by linarith))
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
  have hTX : 1 ≤ T+X := by linarith
  have hBD : 1 ≤ B*D := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hD)]
  have hy₁ := mul_pos hY₁ (RescaledMinusJets.first_pos u)
  have hy₂ := mul_pos hY₂ (RescaledMinusJets.second_pos u)
  have hcomp := norm_iteratedFDeriv_comp_le'
    (f := f) (g := fun w => CoupledPlusInterior.transform χ T (Y₁*RescaledMinusJets.first u) (Y₂*RescaledMinusJets.second u) (X*w))
    (n := j) (N := ∞) (t := Ioi 0) (by rintro _ ⟨v,rfl⟩; exact hfpos v)
    isOpen_Ioi.uniqueDiffOn (contDiffOn_rescaled_transform χ hδ hδ' hT hy₁ hy₂ hX) hf (by simp) z
    (C := W*X^(1-2*δ)*T^(1+2*δ)*(T+X)^j) (D := B*D)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hfpos z)]
      exact (hc i χ T _ _ X (f z) hT hy₁ hy₂ hX hfrange.1 hfrange.2).trans (by gcongr; exact hCW i (hi.trans hj)))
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
    CoupledPlusInterior.transform χ T (Y₁*RescaledMinusJets.first u) (Y₂*RescaledMinusJets.second u) (X*f z)) z‖ ≤ _
  have hgc : ContDiff ℝ ∞ (fun z => CoupledPlusInterior.transform χ T
      (Y₁*RescaledMinusJets.first u) (Y₂*RescaledMinusJets.second u) (X*f z)) :=
    (contDiffOn_rescaled_transform χ hδ hδ' hT hy₁ hy₂ hX).comp_contDiff hf hfpos
  rw [iteratedFDeriv_const_smul_apply' (hgc.contDiffAt.of_le (by simp)),norm_smul]
  calc
    _ ≤ E*((j.factorial : ℝ)*(W*X^(1-2*δ)*T^(1+2*δ)*(T+X)^j)*(B*D)^j) :=
      mul_le_mul hprofile hcomp (norm_nonneg _) (by positivity)
    _ = E*(j.factorial : ℝ)*W*(B*D)^j*X^(1-2*δ)*T^(1+2*δ)*(T+X)^j := by ring
    _ ≤ _ := by gcongr

end DirichletWeylBound.FourierProfilePlusKernel
