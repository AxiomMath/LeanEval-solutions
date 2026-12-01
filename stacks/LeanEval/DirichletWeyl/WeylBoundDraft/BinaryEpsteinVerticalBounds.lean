module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BinaryEpsteinEntireIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.BinaryEpsteinVerticalBounds
open Complex UpperHalfPlane MeasureTheory Set
open BinaryThetaFEPair BinaryThetaDecay BinaryThetaInversion BinaryEpsteinContinuation
variable (q : ℕ) [NeZero q]

/-- Uniformity in the entire imaginary direction follows from the actual theta majorant. -/
lemma tail_bound (A : (Fin 2→Fin q)→ℂ) {K : Set ℍ} (hK : IsCompact K) (B : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ z∈K,∀ s : ℂ,s.re≤B→‖BinaryEpsteinTailIntegral.value q A z s‖≤C := by
  obtain ⟨D,k,hD,hk,hbound⟩ := BinaryThetaNormalizedBounds.compact_tail q A hK
  let f : ℝ→ℝ := fun x=>D*(x^max B 0*Real.exp (-k*x))
  have hf : IntegrableOn f (Ioi 1) := BinaryEpsteinTailIntegral.integrable_majorant hk
  refine ⟨∫x in Ioi 1,f x,?_,?_⟩
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp [f]
    exact mul_nonneg hD (mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one hx.le) _) (Real.exp_pos _).le)
  · intro z hz s hs
    apply norm_integral_le_of_norm_le hf
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact BinaryEpsteinTailIntegral.integrand_bound q A hD hx.le hs (hbound z hz x hx.le)

/-- The literal entire completion is bounded on any closed real strip and compact spatial set. -/
lemma entire_bound (A : (Fin 2→Fin q)→ℂ) {K : Set ℍ} (hK : IsCompact K) (a b : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ z∈K,∀ s : ℂ,a≤s.re→s.re≤b→‖entire q A z s‖≤C := by
  obtain ⟨C,hC,hc⟩ := tail_bound q A hK b
  obtain ⟨D,hD,hd⟩ := tail_bound q (transform q A) hK (1-a)
  refine ⟨C+‖(q:ℂ)⁻¹‖*D,by positivity,?_⟩
  intro z hz s ha hb
  rw [BinaryEpsteinEntireIntegral.entire_eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (hc z hz s hb) (mul_le_mul_of_nonneg_left
    (hd z hz (1-s) (by simp;linarith)) (norm_nonneg _))

/-- Both original pole terms remain uniformly bounded away from the real axis. -/
lemma completed_bound (A : (Fin 2→Fin q)→ℂ) {K : Set ℍ} (hK : IsCompact K) (a b : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ z∈K,∀ s : ℂ,a≤s.re→s.re≤b→1≤|s.im|→‖completed q A z s‖≤C := by
  obtain ⟨C,hC,hc⟩ := entire_bound q A hK a b
  refine ⟨C+‖zeroTerm q A‖+‖(q:ℂ)⁻¹‖*‖zeroTerm q (transform q A)‖,by positivity,?_⟩
  intro z hz s ha hb ht
  have hs : 1≤‖s‖ := ht.trans (Complex.abs_im_le_norm s)
  have hs1 : 1≤‖1-s‖ := by
    have h := Complex.abs_im_le_norm (1-s)
    simp only [sub_im,one_im,zero_sub,abs_neg] at h
    exact ht.trans h
  have hi : ‖s‖⁻¹≤1 := inv_le_one_of_one_le₀ hs
  have hi1 : ‖1-s‖⁻¹≤1 := inv_le_one_of_one_le₀ hs1
  rw [completed_eq]
  calc
    _ ≤ ‖entire q A z s‖+‖(1/s)*zeroTerm q A‖+
      ‖((q:ℂ)⁻¹/(1-s))*zeroTerm q (transform q A)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ C+‖zeroTerm q A‖+‖(q:ℂ)⁻¹‖*‖zeroTerm q (transform q A)‖ := by
      simp only [div_eq_mul_inv,norm_mul,norm_inv,norm_one,one_mul]
      gcongr
      · exact hc z hz s ha hb
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (norm_nonneg (zeroTerm q A))
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left hi1 (inv_nonneg.mpr (norm_nonneg (q:ℂ)))

end DirichletWeylBound.BinaryEpsteinVerticalBounds
