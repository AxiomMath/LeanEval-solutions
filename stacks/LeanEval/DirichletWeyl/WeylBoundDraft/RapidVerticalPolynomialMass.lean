module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinWeightedL1

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.RapidVerticalPolynomialMass
open ProductMellin

/-- In dimension four, radial order k+5 controls the literal degree-k vertical-line mass. -/
theorem exists_bound (ρ : Fin 4 → ℝ) (k : ℕ) : ∃ C : ℝ,0<C ∧
    ∀ W : Space 4 → ℂ,AEStronglyMeasurable W → ∀ B : ℝ,0≤B →
    (∀t : Space 4,(1+‖t‖)^(k+5)*‖W t‖≤B) →
    Integrable (fun t : Space 4 => (1+‖verticalLine ρ t‖)^k*‖W t‖) ∧
    (∫t : Space 4,(1+‖verticalLine ρ t‖)^k*‖W t‖)≤C*B := by
  obtain ⟨C,hC,hb⟩ := MellinWeightedL1.exists_radial_bound 4 k
  refine ⟨(2+‖ρ‖)^k*C,by positivity,?_⟩
  intro W hW B hB hrad
  obtain ⟨hi,hm⟩ := hb W hW B hB (by simpa using hrad)
  have hp (t : Space 4) : (1+‖verticalLine ρ t‖)^k*‖W t‖≤
      (2+‖ρ‖)^k*((1+‖t‖)^k*‖W t‖) := by
    have hl : 1+‖verticalLine ρ t‖≤(2+‖ρ‖)*(1+‖t‖) := by
      have hh : ‖verticalLine ρ t‖≤‖ρ‖+‖t‖ := by
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro i
        calc
          ‖verticalLine ρ t i‖≤|ρ i|+|t i| := by simpa [verticalLine] using norm_add_le ((ρ i):ℂ) ((t i:ℂ)*I)
          _ ≤ _ := add_le_add (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm ρ i)
            (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t i)
      nlinarith [norm_nonneg t,norm_nonneg ρ]
    calc
      _ ≤ ((2+‖ρ‖)*(1+‖t‖))^k*‖W t‖ := by gcongr
      _ = _ := by rw [mul_pow];ring
  have hcline : Continuous (verticalLine ρ) := continuous_pi (fun i => continuous_const.add
    ((Complex.continuous_ofReal.comp (contDiff_coordinate i).continuous).mul continuous_const))
  have hc : Continuous (fun t : Space 4 => (1+‖verticalLine ρ t‖)^k) :=
    (continuous_const.add hcline.norm).pow k
  have hmeasure := hc.aestronglyMeasurable.mul hW.norm
  have hi' := (hi.const_mul ((2+‖ρ‖)^k)).mono' hmeasure (Filter.Eventually.of_forall (fun t => by
    change ‖(1+‖verticalLine ρ t‖)^k*‖W t‖‖≤_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hp t))
  refine ⟨hi',?_⟩
  calc
    _ ≤ ∫t : Space 4,(2+‖ρ‖)^k*((1+‖t‖)^k*‖W t‖) := integral_mono hi' (hi.const_mul _) hp
    _ = (2+‖ρ‖)^k*(∫t : Space 4,(1+‖t‖)^k*‖W t‖) := integral_const_mul _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hm (show 0≤(2+‖ρ‖)^k by positivity)]

end DirichletWeylBound.RapidVerticalPolynomialMass
