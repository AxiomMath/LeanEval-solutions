module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.OffstationaryIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff
namespace DirichletWeylBound.TriplePhaseUniformBound
open TriplePhaseGeometry TriplePhaseStationaryAmplitude

/-- Exact normalization of the arbitrary affine frequency at height H. -/
def parameters (s H : ℝ) (m : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => s*m i/H

lemma integral_eq {s H : ℝ} (hs : s^2=1) (hH : H≠0) (m : Fin 3 → ℝ) (f : Vector → ℂ) :
    TriplePhaseIntegral.integral s H 1 m f =
      TriplePhaseStationaryIntegral.integral s H (parameters s H m) f := by
  apply integral_congr_ae
  filter_upwards [] with u
  have he : phase (s*H) m u=H*phase s (fun i => s*parameters s H m i) u := by
    unfold phase parameters
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    field_simp
    linear_combination (m 0*u 0+m 1*u 1+m 2*u 2)*hs
  change exp ((I*((2*Real.pi/1:ℝ):ℂ))*(phase (s*H) m u:ℂ))*f u = _
  rw [he]
  push_cast
  ring_nf

/-- Every arbitrary frequency lies in the compact stationary parameter region or the proved offstationary region. -/
lemma stationary_or_offstationary {s H : ℝ} (hs : s^2=1) (hH : 0<H) (m : Fin 3 → ℝ) :
    parameters s H m ∈ parameterBox ∨ OffstationaryIntegral.Offstationary s H m := by
  by_cases hoff : OffstationaryIntegral.Offstationary s H m
  · exact Or.inr hoff
  · left
    have h (i : Fin 3) : ¬ OffstationarySlice.Offstationary s H (m i) := fun hi => hoff ⟨i,hi⟩
    have hsabs : |s|=1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
    have hh (i : Fin 3) : H/4 < |m i| ∧ |m i|<4*H ∧ 0<s*m i := by
      have hi := h i
      unfold OffstationarySlice.Offstationary at hi
      exact ⟨lt_of_not_ge (fun h => hi (Or.inr (Or.inl h))),
        lt_of_not_ge (fun h => hi (Or.inr (Or.inr h))),lt_of_not_ge (fun h => hi (Or.inl h))⟩
    have he (i : Fin 3) : s*m i=|m i| := by
      calc
        _ = |s*m i| := (abs_of_pos (hh i).2.2).symm
        _ = |m i| := by rw [abs_mul,hsabs,one_mul]
    constructor <;> intro i
    · unfold parameters
      rw [he]
      exact (le_div_iff₀ hH).mpr (by linarith [(hh i).1])
    · unfold parameters
      rw [he]
      exact (div_le_iff₀ hH).mpr (by linarith [(hh i).2.1])

lemma norm_main_le {a : Fin 3 → ℝ} (ha : a∈parameterBox) {H : ℝ} (hH : 0<H)
    (s : ℝ) (f : Vector → ℂ) {B : ℝ} (_hB : 0≤B) (hb : ∀ u, ‖f u‖≤B) :
    ‖TriplePhaseStationaryIntegral.main s H a f‖≤32*B*H^(-3/2:ℝ) := by
  have hp := TriplePhaseStationaryIntegral.parameter_positive ha
  have hprod : a 0*a 1*a 2≤8*8*8 := by
    exact mul_le_mul (mul_le_mul (ha.2 0) (ha.2 1) (hp 1).le (by norm_num))
      (ha.2 2) (hp 2).le (by norm_num)
  have hsqrt : Real.sqrt (2*(a 0*a 1*a 2))≤32 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith
  rw [TriplePhaseStationaryIntegral.main_eq ha hH,norm_mul,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    TriplePhaseStationaryIntegral.cubicFactor,Complex.norm_exp_I_mul_ofReal,mul_one]
  have he : -I*(s:ℂ)*Real.pi/4=I*((-s*Real.pi/4:ℝ):ℂ) := by push_cast;ring
  rw [he,Complex.norm_exp_I_mul_ofReal,mul_one]
  calc
    _ ≤ (H^(-3/2:ℝ)*32)*B := by gcongr; exact hb _
    _ = _ := by ring

/-- A genuine all-frequency three-dimensional bound, including stationary and boundary cases. -/
theorem exists_bound : ∃ C : ℝ, 0<C ∧ ∀ (s H : ℝ) (m : Fin 3 → ℝ), s^2=1 → 1≤H →
    ∀ f : Vector → ℂ, ContDiff ℝ ∞ f → Function.support f ⊆ TriplePhaseIntegral.unitBox →
    ∀ B : ℝ, 0≤B → (∀ j≤6, ∀ u, ‖iteratedFDeriv ℝ j f u‖≤B) →
      ‖TriplePhaseIntegral.integral s H 1 m f‖≤C*B*H^(-3/2:ℝ) := by
  obtain ⟨C,hC,hCb⟩ := TriplePhaseStationaryIntegral.exists_stationary_bound
  obtain ⟨D,hD,hDb⟩ := OffstationaryIntegral.exists_bound 2
  refine ⟨C+32+D,by positivity,?_⟩
  intro s H m hs hH f hf hsupport B hB hb
  have hH0 : 0<H := by linarith
  have hpow : 0≤H^(-3/2:ℝ) := Real.rpow_nonneg hH0.le _
  rcases stationary_or_offstationary hs hH0 m with ha | hoff
  · rw [integral_eq hs hH0.ne']
    have hr := hCb s H hs hH0 (parameters s H m) ha f hf hsupport B hB hb
    have hm := norm_main_le ha hH0 s f hB (fun u => by simpa only [norm_iteratedFDeriv_zero] using hb 0 (by norm_num) u)
    have he : H^(-5/2:ℝ)≤H^(-3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
    have hn := norm_add_le (TriplePhaseStationaryIntegral.integral s H (parameters s H m) f-
      TriplePhaseStationaryIntegral.main s H (parameters s H m) f)
      (TriplePhaseStationaryIntegral.main s H (parameters s H m) f)
    rw [sub_add_cancel] at hn
    apply (hn.trans (add_le_add hr hm)).trans
    calc
      _ ≤ C*B*H^(-3/2:ℝ)+32*B*H^(-3/2:ℝ) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hD.le hB) hpow]
  · have h := hDb s H 1 m hs hH0 one_ne_zero hoff f hf hsupport B hB (fun j hj u => hb j (by omega) u)
    have hF : H≤OffstationaryIntegral.frequencyScale H m :=
      le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => abs_nonneg (m i)))
    have hF0 := OffstationaryIntegral.frequencyScale_pos hH0 m
    have he : (1/OffstationaryIntegral.frequencyScale H m)^2≤H^(-3/2:ℝ) := by
      calc
        _ ≤ (1/H)^2 := by gcongr
        _ = H^(-2:ℝ) := by rw [Real.rpow_neg hH0.le]; norm_num [one_div,inv_pow]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
    simp only [abs_one] at h
    apply h.trans
    calc
      _ ≤ D*B*H^(-3/2:ℝ) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0≤C+32) hB) hpow]

end DirichletWeylBound.TriplePhaseUniformBound
