module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortGammaPolynomial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.LowSeedGammaStrip
open Complex Set

/-- A Gamma-half comparison on the closed strip needed by the low seed contour. -/
theorem exists_relative_bound : ∃ C : ℝ, 0 < C ∧ ∀ a t : ℝ,
    a ∈ Icc (1/4 : ℝ) (11/4) →
    ‖Gamma ((a : ℂ) + I * (t : ℂ))‖ ≤
      C * (1 + |t|)^3 * ‖Gamma ((1/2 : ℂ) + I * (t : ℂ))‖ := by
  obtain ⟨A, hA, hp⟩ := GL2InteriorGamma.exists_Gamma_positive_shift (1/4) 3 (by norm_num)
  obtain ⟨B, hB, hn⟩ := GL2InteriorGamma.exists_Gamma_negative_shift (1/4) 3 (by norm_num)
  obtain ⟨C, hC, hc⟩ := ShortGammaPolynomial.exists_relative_bound
  refine ⟨(A+B)*C, by positivity, ?_⟩
  intro a t ha
  let m : ℝ := (a+1)/2
  have hm : m ∈ Icc (1/2 : ℝ) (5/2) := by
    dsimp [m]; constructor <;> linarith [ha.1, ha.2]
  have hmid := (hc m t hm).1
  have hH : 1 ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hstep : ‖Gamma ((a : ℂ) + I * (t : ℂ))‖ ≤
      (A+B)*(1+|t|)*‖Gamma ((m : ℂ) + I * (t : ℂ))‖ := by
    by_cases ham : m ≤ a
    · have hd : 0 ≤ a-m := sub_nonneg.mpr ham
      have hd1 : a-m ≤ 1 := by dsimp [m]; linarith [ha.2]
      have h := hp m (a-m) t (by linarith [hm.1]) (by linarith [hm.2]) hd hd1
      rw [add_sub_cancel] at h
      have hpow : (1+|t|)^(a-m) ≤ 1+|t| := by
        simpa using Real.rpow_le_rpow_of_exponent_le hH hd1
      calc
        _ ≤ A*(1+|t|)^(a-m)*‖Gamma ((m : ℂ)+I*(t : ℂ))‖ := h
        _ ≤ (A+B)*(1+|t|)*‖Gamma ((m : ℂ)+I*(t : ℂ))‖ := by gcongr; linarith
    · have hd : 0 ≤ m-a := by linarith
      have hd1 : m-a ≤ 1 := by dsimp [m]; linarith [ha.1]
      have h := hn m (m-a) t (by linarith [ha.1]) (by linarith [hm.2]) hd hd1
      rw [sub_sub_cancel] at h
      have hpow : (1+|t|)^(-(m-a)) ≤ 1+|t| :=
        (Real.rpow_le_one_of_one_le_of_nonpos hH (by linarith)).trans hH
      calc
        _ ≤ B*(1+|t|)^(-(m-a))*‖Gamma ((m : ℂ)+I*(t : ℂ))‖ := h
        _ ≤ (A+B)*(1+|t|)*‖Gamma ((m : ℂ)+I*(t : ℂ))‖ := by gcongr; linarith
  calc
    _ ≤ (A+B)*(1+|t|)*‖Gamma ((m : ℂ)+I*(t : ℂ))‖ := hstep
    _ ≤ (A+B)*(1+|t|)*(C*(1+|t|)^2*‖Gamma ((1/2 : ℂ)+I*(t : ℂ))‖) := by gcongr
    _ = _ := by ring

/-- The sharp hyperbolic factor is retained instead of replaced by a pure exponential. -/
theorem exists_cosh_bound : ∃ C : ℝ, 0 < C ∧ ∀ a t : ℝ,
    a ∈ Icc (1/4 : ℝ) (11/4) →
    ‖Gamma ((a : ℂ) + I * (t : ℂ))‖ ≤
      C * (1 + |t|)^3 / Real.sqrt (Real.cosh (Real.pi*t)) := by
  obtain ⟨C,hC,hb⟩ := exists_relative_bound
  refine ⟨C*Real.sqrt Real.pi, by positivity, ?_⟩
  intro a t ha
  calc
    _ ≤ C*(1+|t|)^3*‖Gamma ((1/2 : ℂ)+I*(t : ℂ))‖ := hb a t ha
    _ = _ := by rw [BesselJ.norm_Gamma_half_imaginary]; ring

end DirichletWeylBound.LowSeedGammaStrip
