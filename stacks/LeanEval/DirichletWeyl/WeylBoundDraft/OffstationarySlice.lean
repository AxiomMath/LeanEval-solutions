module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseNonstationary

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.OffstationarySlice
open TriplePhaseCoefficients TriplePhaseNonstationary CompactPartialIBP

def Offstationary (s H M : ℝ) : Prop := s*M≤0 ∨ |M|≤H/4 ∨ 4*H≤|M|

def scale (H M : ℝ) : ℝ := H+|M|
def signedHeight (s H M : ℝ) : ℝ := s*H/scale H M
def signedFrequency (H M : ℝ) : ℝ := M/scale H M

lemma scale_pos {H M : ℝ} (hH : 0<H) : 0<scale H M := by
  unfold scale; positivity

lemma parameters_mem {s H M : ℝ} (hs : s^2=1) (hH : 0<H) :
    signedHeight s H M ∈ Icc (-1 : ℝ) 1 ∧ signedFrequency H M ∈ Icc (-1 : ℝ) 1 := by
  have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have hL := scale_pos (M := M) hH
  have h1 : |signedHeight s H M|≤1 := by
    rw [signedHeight,abs_div,abs_mul,hsabs,one_mul,abs_of_pos hH,abs_of_pos hL]
    apply (div_le_one hL).mpr
    exact le_add_of_nonneg_right (abs_nonneg M)
  have h2 : |signedFrequency H M|≤1 := by
    rw [signedFrequency,abs_div,abs_of_pos hL]
    apply (div_le_one hL).mpr
    exact le_add_of_nonneg_left hH.le
  exact ⟨abs_le.mp h1,abs_le.mp h2⟩

lemma ratio_bounds {A u : ℝ} (hA : A∈Icc (1/2 : ℝ) 2) (hu : u∈Icc (1/2 : ℝ) 2) :
    A/Real.sqrt u ∈ Icc (1/3 : ℝ) 3 := by
  have hr : 0<Real.sqrt u := Real.sqrt_pos.mpr (by linarith [hu.1])
  have he := Real.sq_sqrt (by linarith [hu.1] : 0≤u)
  have hl : (2/3 : ℝ) ≤ Real.sqrt u := by nlinarith [hu.1]
  have hh : Real.sqrt u ≤ 3/2 := by nlinarith [hu.2]
  constructor
  · exact (le_div_iff₀ hr).mpr (by nlinarith [hA.1])
  · exact (div_le_iff₀ hr).mpr (by nlinarith [hA.2])

lemma slope_lower {s H a M : ℝ} (hs : s^2=1) (hH : 0<H)
    (ha : a∈Icc (1/3 : ℝ) 3) (hoff : Offstationary s H M) :
    scale H M/16 ≤ |s*H*a-M| := by
  have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have hHa : |s*H*a|=H*a := by
    rw [abs_mul,abs_mul,hsabs,one_mul,abs_of_pos hH,abs_of_nonneg (by linarith [ha.1])]
  have hprod := mul_le_mul_of_nonneg_left ha.1 hH.le
  rcases hoff with hm | hm | hm
  · rcases sq_eq_one_iff.mp hs with rfl | rfl
    · have hM : M≤0 := by simpa using hm
      rw [one_mul,abs_of_nonneg (by nlinarith : 0≤H*a-M)]
      unfold scale
      rw [abs_of_nonpos hM]
      nlinarith
    · have hM : 0≤M := by simpa using hm
      rw [neg_one_mul,abs_of_nonpos (by nlinarith : -H*a-M≤0)]
      unfold scale
      rw [abs_of_nonneg hM]
      nlinarith
  · have hb := abs_sub_abs_le_abs_sub (s*H*a) M
    rw [hHa] at hb
    unfold scale
    linarith
  · have hb := abs_sub_abs_le_abs_sub M (s*H*a)
    rw [hHa,abs_sub_comm M] at hb
    have hh := mul_le_mul_of_nonneg_left ha.2 hH.le
    unfold scale
    linarith

/-- A quantitative lower bound for the derivative of the genuine dyadic slice. -/
theorem derivative_lower {s H A M : ℝ} (hs : s^2=1) (hH : 0<H)
    (hA : A∈Icc (1/2 : ℝ) 2) (hoff : Offstationary s H M) (K : ℝ)
    {u : ℝ} (hu : u∈Icc (1/2 : ℝ) 2) :
    scale H M/16 ≤ |deriv (slicePhase s H A M K) u| := by
  rw [deriv_slicePhase _ _ _ _ _ hu]
  simpa only [mul_div_assoc] using slope_lower hs hH (ratio_bounds hA hu) hoff

lemma normalized_slope {s H A M : ℝ} (K : ℝ) {u : ℝ} (hu : u∈Icc (1/2 : ℝ) 2) :
    OffstationaryCoefficients.slope (signedHeight s H M,signedFrequency H M,A,u) =
      deriv (slicePhase s H A M K) u / scale H M := by
  rw [deriv_slicePhase _ _ _ _ _ hu]
  unfold OffstationaryCoefficients.slope signedHeight signedFrequency
  rw [root_eq (by linarith [hu.1])]
  ring

/-- The smooth coefficient equals the actual normalized reciprocal derivative. -/
theorem reciprocal_identity {s H A M : ℝ} (hs : s^2=1) (hH : 0<H)
    (hA : A∈Icc (1/2 : ℝ) 2) (hoff : Offstationary s H M) (K : ℝ)
    {u : ℝ} (hu : u∈Icc (1/2 : ℝ) 2) :
    OffstationaryCoefficients.coefficient (signedHeight s H M,signedFrequency H M,A,u) *
      ((deriv (slicePhase s H A M K) u : ℝ) : ℂ) = (scale H M : ℂ) := by
  have hL := scale_pos (M := M) hH
  have hb : (1/16 : ℝ) ≤ |OffstationaryCoefficients.slope
      (signedHeight s H M,signedFrequency H M,A,u)| := by
    rw [normalized_slope K hu,abs_div,abs_of_pos hL]
    exact (le_div_iff₀ hL).mpr (by linarith [derivative_lower hs hH hA hoff K hu])
  have he := OffstationaryCoefficients.coefficient_mul hb
  rw [normalized_slope K hu,Complex.ofReal_div,← mul_div_assoc] at he
  exact (div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hL.ne')).mp he

/-- Arbitrary-order scalar decay with the full frequency scale. -/
theorem exists_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ s H A M K c : ℝ, s^2=1 → 0<H → Offstationary s H M →
      A∈Icc (1/2 : ℝ) 2 → c≠0 →
    ∀ a : ℝ → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ Icc (1/2 : ℝ) 2 →
    ∀ B : ℝ, 0≤B → (∀ j≤n, ∀ u∈Icc (1/2 : ℝ) 2, ‖iteratedDeriv j a u‖≤B) →
      ‖∫ u : ℝ, exp ((I*((2*Real.pi/c : ℝ) : ℂ))*(slicePhase s H A M K u : ℂ))*a u‖ ≤
        C*B*(|c|/(2*Real.pi*scale H M))^n := by
  obtain ⟨D,hD,hDb⟩ := OffstationaryCoefficients.exists_derivative_bound n
  let C := (2-(1/2 : ℝ)+2)*jetConstant n 0 D+1
  have hj := jetConstant_nonneg n 0 (by linarith : 0≤D)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro s H A M K c hs hH hoff hA hc a ha hsa B hB hb
  have hL := scale_pos (M := M) hH
  have hp := parameters_mem (M := M) hs hH
  have hraw := norm_integral_le n (2*Real.pi/c) (scale H M) D B (by norm_num : (1/2 : ℝ)≤2)
    (contDiff_slicePhase _ _ _ _ _) (OffstationaryCoefficients.contDiff_slice _ _ _) ha hsa
    (by linarith) hB (fun j hj u hu => hDb _ _ _ _ hp.1 hp.2 hA hu j hj) hb
    (fun u hu => reciprocal_identity hs hH hA hoff K hu)
    (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hc) hL.ne')
  change ‖∫ u : ℝ, exp ((I*((2*Real.pi/c : ℝ) : ℂ))*(slicePhase s H A M K u : ℂ))*a u‖ ≤ _ at hraw
  have he : |(2*Real.pi/c)*scale H M| = (2*Real.pi*scale H M)/|c| := by
    simp only [abs_mul,abs_div,abs_of_pos hL,abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ)<2)]
    ring
  rw [he,div_pow,div_div_eq_mul_div] at hraw
  apply hraw.trans
  dsimp [C]
  rw [div_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg hB (pow_nonneg (abs_nonneg c) n)]

end DirichletWeylBound.OffstationarySlice
