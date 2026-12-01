module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.ExponentialPhaseMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ExponentialPhaseLowerTail
open Complex Real MeasureTheory Set ProductMellin
open ExponentialPhaseBound ExponentialPhaseSigned ExponentialPhaseMellin OneDimensionalMellin CubicPhaseMellin
open scoped ContDiff ComplexConjugate

/-- Signed lower spectral tail from the already proved repeated nonstationary IBP. -/
theorem exists_signed_lower_bound (N : ℕ) {u₀ u₁ : ℝ} (hu : u₀ < u₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ Icc u₀ u₁ →
      ∀ P t B : ℝ, 1 ≤ |P| → 0 ≤ B →
      (∀ j ≤ N, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j a u‖ ≤ B) →
      |t| ≤ Real.exp u₀*|P|/2 →
      ‖F P t a‖ ≤ C*B*(1+|P|+|t|)^(-(N:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := ExponentialPhaseTail.exists_tail_bound N hu
  refine ⟨C,hC,?_⟩
  intro a ha hs P t B hP hB hab ht
  by_cases hp : 0 ≤ P
  · rw [abs_of_nonneg hp] at hP ht ⊢
    exact hb a ha hs P t B hP hB hab (Or.inl (by nlinarith [le_abs_self t]))
  · have ha' : ContDiff ℝ ∞ (fun u => conj (a u)) := Complex.conjCLE.contDiff.comp ha
    have hs' : Function.support (fun u => conj (a u)) ⊆ Icc u₀ u₁ := by
      intro u hu'; exact hs (by simpa using hu')
    rw [abs_of_neg (lt_of_not_ge hp)] at hP ht ⊢
    have h := hb _ ha' hs' (-P) (-t) B hP hB (by
      intro j hj u hu'
      rw [iteratedDeriv_conj j ha,Complex.norm_conj]
      exact hab j hj u hu') (Or.inl (by nlinarith [neg_le_abs t]))
    simpa only [F_conj,Complex.norm_conj,abs_neg] using h

/-- The genuine logarithmic amplitude on an arbitrary real-part Mellin line. -/
def weightedLogAmplitude (η : ℝ → ℂ) (σ u : ℝ) : ℂ := Complex.exp ((σ*u:ℝ):ℂ)*η (Real.exp u)

lemma contDiff_weightedLogAmplitude {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η) (σ : ℝ) :
    ContDiff ℝ ∞ (weightedLogAmplitude η σ) := by
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).cexp).mul
    (hη.comp Real.contDiff_exp)

lemma support_weightedLogAmplitude {η : ℝ → ℂ} {u₀ u₁ : ℝ}
    (hs : Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁)) (σ : ℝ) :
    Function.support (weightedLogAmplitude η σ) ⊆ Icc u₀ u₁ := by
  intro u hu
  apply support_logAmplitude hs
  intro hz
  exact hu (by simp [weightedLogAmplitude,logAmplitude] at hz ⊢; exact hz)

/-- Exact compatibility with the genuine scalar Mellin transform, including the real part. -/
lemma mellin_eq_F (η : ℝ → ℂ) (P σ t : ℝ) :
    _root_.mellin (phaseProfile η P) ((σ:ℂ)+(-t:ℂ)*I) = F P t (weightedLogAmplitude η σ) := by
  have he (f : ℝ → ℂ) (s : ℂ) : _root_.mellin f s = ProductMellin.mellin (OneDimensionalMellin.lift f) (fun _ => s) := by
    rw [ProductMellin.mellin,← measurePreserving_equivalence.setIntegral_preimage_emb equivalence.measurableEmbedding]
    have hpre : equivalence ⁻¹' (positive (d := 1)) = Ioi (0:ℝ) := by
      ext y
      simp [equivalence_apply,point,positive]
    rw [hpre]
    simp [equivalence_apply,OneDimensionalMellin.lift,point,_root_.mellin,smul_eq_mul]
  rw [he,ProductMellin.mellin_eq_logIntegral,integral_point,F,
    ← integral_neg_eq_self (fun u : ℝ => Complex.exp (I*(phase P t u : ℂ))*weightedLogAmplitude η σ u)]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [point,OneDimensionalMellin.lift,ProductMellin.expPoint,Fin.sum_univ_one,phaseProfile,weightedLogAmplitude]
  rw [mul_left_comm,← Complex.exp_add,mul_comm,← mul_assoc,← Complex.exp_add]
  congr 2
  simp only [ExponentialPhaseBound.phase]
  push_cast
  ring

/-- Uniform compact-line scalar lower tail with its actual weighted logarithmic jets.
The constant is independent even of the chosen compact set of real parts. -/
theorem exists_mellin_lower_bound (N : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set ℝ, IsCompact K →
      ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η → Function.support η ⊆ Icc a b →
      ∀ B : ℝ, 0 ≤ B →
      (∀ σ ∈ K, ∀ j ≤ N, ∀ u ∈ Icc (Real.log a) (Real.log b),
        ‖iteratedDeriv j (weightedLogAmplitude η σ) u‖ ≤ B) →
      ∀ P σ t : ℝ, 1 ≤ |P| → σ ∈ K → |t| ≤ a*|P|/2 →
      ‖_root_.mellin (phaseProfile η P) ((σ:ℂ)+(-t:ℂ)*I)‖ ≤ C*B*|P|^(-(N:ℝ)) := by
  have hb : 0 < b := ha.trans hab
  obtain ⟨C,hC,hbound⟩ := exists_signed_lower_bound N (Real.log_lt_log ha hab)
  refine ⟨C,hC,?_⟩
  intro K _hK η hη hs B hB hjet P σ t hP hσ ht
  rw [mellin_eq_F]
  have hs' : Function.support η ⊆ Icc (Real.exp (Real.log a)) (Real.exp (Real.log b)) := by
    simpa only [Real.exp_log ha,Real.exp_log hb] using hs
  have h := hbound _ (contDiff_weightedLogAmplitude hη σ) (support_weightedLogAmplitude hs' σ)
    P t B hP hB (hjet σ hσ) (by simpa only [Real.exp_log ha] using ht)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hB)
  apply Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [abs_nonneg t])
  exact neg_nonpos.mpr (Nat.cast_nonneg _)

/-- A global polynomial spectral majorant retaining arbitrary inverse phase powers.
The large-frequency part uses a true compact-support integral bound. -/
theorem exists_weighted_bound (N : ℕ) {u₀ u₁ : ℝ} (hu : u₀ < u₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ → ℂ, ContDiff ℝ ∞ a → Function.support a ⊆ Icc u₀ u₁ →
      ∀ P t B : ℝ, 1 ≤ |P| → 0 ≤ B →
      (∀ j ≤ N, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j a u‖ ≤ B) →
      |P|^N*‖F P t a‖ ≤ C*B*(1+|t|)^N := by
  obtain ⟨C,hC,hbound⟩ := exists_signed_lower_bound N hu
  let D := (u₁-u₀)*(2/Real.exp u₀)^N
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨C+D,by positivity,?_⟩
  intro a ha hs P t B hP hB hb
  have hP0 : 0 < |P| := by linarith
  have hbase : 1 ≤ (1+|t|)^N := one_le_pow₀ (by linarith [abs_nonneg t])
  by_cases ht : |t| ≤ Real.exp u₀*|P|/2
  · have h := hbound a ha hs P t B hP hB hb ht
    have hp : (1+|P|+|t|)^(-(N:ℝ)) ≤ |P|^(-(N:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hP0 (by linarith [abs_nonneg t]) (neg_nonpos.mpr (Nat.cast_nonneg N))
    have h' := h.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    rw [Real.rpow_neg_natCast,zpow_neg,zpow_natCast,← div_eq_mul_inv] at h'
    have hm : |P|^N*‖F P t a‖ ≤ C*B := by
      simpa only [mul_comm (|P|^N)] using (le_div_iff₀ (pow_pos hP0 N)).mp h'
    apply hm.trans
    calc
      C*B ≤ (C+D)*B := mul_le_mul_of_nonneg_right (by linarith) hB
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hbase
  · have hF : ‖F P t a‖ ≤ B*(u₁-u₀) := by
      rw [F,ExponentialPhaseTail.integral_supported_eq_interval hu.le (by
        intro u hu'
        exact hs (by intro hz; exact hu' (by simp only [hz,mul_zero])))]
      apply (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
        (by rw [abs_of_pos (sub_pos.mpr hu)])
      intro u hu'
      rw [norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
      exact hb 0 (Nat.zero_le N) u (by simpa only [uIcc_of_le hu.le] using uIoc_subset_uIcc hu')
    have hscale : |P| ≤ (2/Real.exp u₀)*(1+|t|) := by
      have hexp := Real.exp_pos u₀
      calc
        _ ≤ (2*(1+|t|))/Real.exp u₀ := (le_div_iff₀ hexp).mpr (by nlinarith)
        _ = _ := by ring
    have hp := pow_le_pow_left₀ (abs_nonneg P) hscale N
    rw [mul_pow] at hp
    calc
      _ ≤ ((2/Real.exp u₀)^N*(1+|t|)^N)*(B*(u₁-u₀)) :=
        mul_le_mul hp hF (norm_nonneg _) (by positivity)
      _ = D*B*(1+|t|)^N := by dsimp [D]; ring
      _ ≤ _ := by gcongr; linarith

/-- Actual scalar phase spectrum majorant, with no assertion of spectral compact support. -/
theorem exists_spectrum_weighted_bound (N : ℕ) {u₀ u₁ : ℝ} (hu : u₀ < u₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ → ℂ, ContDiff ℝ ∞ η →
      Function.support η ⊆ Icc (Real.exp u₀) (Real.exp u₁) →
      ∀ P B : ℝ, 1 ≤ |P| → 0 ≤ B →
      (∀ j ≤ N, ∀ u ∈ Icc u₀ u₁, ‖iteratedDeriv j (logAmplitude η) u‖ ≤ B) →
      ∀ t : ℝ, |P|^N*‖OneDimensionalMellin.spectrum (phaseProfile η P) t‖ ≤ C*B*(1+|t|)^N := by
  obtain ⟨C,hC,hb⟩ := exists_weighted_bound N hu
  refine ⟨C,hC,?_⟩
  intro η hη hs P B hP hB hjet t
  have h := hb _ (contDiff_logAmplitude hη) (support_logAmplitude hs) P (-t) B hP hB hjet
  simpa only [← spectrum_eq_F,neg_neg,abs_neg] using h

end DirichletWeylBound.ExponentialPhaseLowerTail
