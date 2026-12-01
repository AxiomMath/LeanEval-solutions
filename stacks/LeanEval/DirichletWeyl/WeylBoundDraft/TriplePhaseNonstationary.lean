module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactPartialIBP
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseCoefficients
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.TriplePhaseNonstationary
open TriplePhaseCoefficients CompactPartialIBP

/-- A smooth extension of the actual phase on a dyadic coordinate slice. -/
def slicePhase (s H A M K u : ℝ) : ℝ := 2*s*H*A*root u-M*u-K

def parameter (s H M : ℝ) : ℝ := H/(H-s*M)

lemma parameter_mem {s H M : ℝ} (hH : 0<H) (hM : s*M≤0) : parameter s H M ∈ Icc (0 : ℝ) 1 := by
  have hd : 0<H-s*M := by linarith
  constructor
  · exact (div_pos hH hd).le
  · exact (div_le_one hd).mpr (by linarith)

lemma contDiff_slicePhase (s H A M K : ℝ) : ContDiff ℝ ∞ (slicePhase s H A M K) :=
  ((contDiff_const.mul contDiff_root).sub (contDiff_const.mul contDiff_id)).sub contDiff_const

lemma deriv_slicePhase (s H A M K : ℝ) {u : ℝ} (hu : u ∈ Icc (1/2 : ℝ) 2) :
    deriv (slicePhase s H A M K) u = s*H*A/Real.sqrt u-M := by
  have h := (((hasDerivAt_root (by linarith [hu.1])).const_mul (2*s*H*A)).sub
    ((hasDerivAt_id u).const_mul M)).sub_const K
  have hh : HasDerivAt (slicePhase s H A M K) (s*H*A/Real.sqrt u-M) u := by
    refine HasDerivAt.congr_deriv (f' := 2*s*H*A*(1/(2*Real.sqrt u))-M*1) h ?_
    field_simp
  exact hh.deriv

/-- The fixed coefficient is the actual normalized reciprocal derivative for every wrong-sign frequency. -/
theorem reciprocal_identity {s H A M : ℝ} (hs : s^2=1) (hH : 0<H) (hM : s*M≤0)
    (hA : A ∈ Icc (1/2 : ℝ) 2) (K : ℝ) {u : ℝ} (hu : u ∈ Icc (1/2 : ℝ) 2) :
    coefficient (parameter s H M,A,u)*((deriv (slicePhase s H A M K) u : ℝ) : ℂ)=(s*H : ℝ) := by
  have hp := parameter_mem hH hM
  rw [coefficient_eq hp hA hu,deriv_slicePhase s H A M K hu,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have hu0 : 0<u := by linarith [hu.1]
  have hr := Real.sqrt_pos.mpr hu0
  have hd : 0<H-s*M := by linarith
  have ha : 0<A := by linarith [hA.1]
  have hden : 0<parameter s H M*A/Real.sqrt u+1-parameter s H M := by
    have hpar : 0<parameter s H M := div_pos hH hd
    have hpos := div_pos (mul_pos hpar ha) hr
    linarith [hp.2]
  dsimp [parameter] at hden ⊢
  have hd2 : 0<H*A-s*M*Real.sqrt u := by
    have hp2 := mul_pos hH ha
    have hm2 := mul_nonpos_of_nonpos_of_nonneg hM hr.le
    linarith
  field_simp [hd.ne',hr.ne',hd2.ne',hH.ne']
  refine (div_eq_iff ?_).mpr ?_
  · convert hd2.ne' using 1
    ring
  · linear_combination M*Real.sqrt u*hs

/-- Exact scalar L1 remainder with the true 2π/c normalization. -/
theorem slice_L1_remainder (n : ℕ) {s H A M : ℝ} (hs : s^2=1) (hH : 0<H) (hM : s*M≤0)
    (hA : A ∈ Icc (1/2 : ℝ) 2) (K c : ℝ) (hc : c≠0) {a : ℝ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hsa : Function.support a ⊆ Icc (1/2 : ℝ) 2) :
    ‖∫ u : ℝ, exp ((I*((2*Real.pi/c : ℝ) : ℂ))*(slicePhase s H A M K u : ℂ))*a u‖ ≤
      (∫ u : ℝ, ‖jet n (fun v => coefficient (parameter s H M,A,v)) a u‖)/
        |(2*Real.pi/c)*(s*H)|^n := by
  exact norm_integral_le_L1 n (2*Real.pi/c) (s*H) (contDiff_slicePhase _ _ _ _ _)
    (contDiff_slice _ _) ha hsa (fun u hu => reciprocal_identity hs hH hM hA K hu)
    (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hc)
      (mul_ne_zero (TriplePhaseGeometry.sign_ne_zero hs) hH.ne'))

/-- Arbitrary-order decay in the forbidden-sign regime, with constants preceding all phase parameters. -/
theorem exists_slice_bound (n : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ s H A M K c : ℝ, s^2=1 → 0<H → s*M≤0 → A ∈ Icc (1/2 : ℝ) 2 → c≠0 →
    ∀ a : ℝ → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ Icc (1/2 : ℝ) 2 →
    ∀ B : ℝ, 0≤B → (∀ j≤n, ∀ u ∈ Icc (1/2 : ℝ) 2, ‖iteratedDeriv j a u‖≤B) →
      ‖∫ u : ℝ, exp ((I*((2*Real.pi/c : ℝ) : ℂ))*(slicePhase s H A M K u : ℂ))*a u‖ ≤
        C*B*(|c|/(2*Real.pi*H))^n := by
  obtain ⟨D,hD,hDb⟩ := exists_derivative_bound n
  let C := (2-(1/2 : ℝ)+2)*jetConstant n 0 D+1
  have hj := jetConstant_nonneg n 0 (by linarith : 0≤D)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro s H A M K c hs hH hM hA hc a ha hsa B hB hb
  have hs0 := TriplePhaseGeometry.sign_ne_zero hs
  have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have hraw := norm_integral_le n (2*Real.pi/c) (s*H) D B (by norm_num : (1/2 : ℝ)≤2)
    (contDiff_slicePhase _ _ _ _ _) (contDiff_slice _ _) ha hsa (by linarith) hB
    (fun j hj u hu => hDb _ _ _ (parameter_mem hH hM) hA hu j hj) hb
    (fun u hu => reciprocal_identity hs hH hM hA K hu)
    (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hc) (mul_ne_zero hs0 hH.ne'))
  change ‖∫ u : ℝ, exp ((I*((2*Real.pi/c : ℝ) : ℂ))*(slicePhase s H A M K u : ℂ))*a u‖ ≤ _ at hraw
  have he : |(2*Real.pi/c)*(s*H)| = (2*Real.pi*H)/|c| := by
    simp only [abs_mul,abs_div,hsabs,abs_of_pos hH,abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ)<2),one_mul]
    ring
  rw [he,div_pow,div_div_eq_mul_div] at hraw
  apply hraw.trans
  dsimp [C]
  rw [div_pow,← mul_div_assoc]
  have hcpos := abs_pos.mpr hc
  have hpipos := Real.pi_pos
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg hB (pow_nonneg (abs_nonneg c) n)]

end DirichletWeylBound.TriplePhaseNonstationary
