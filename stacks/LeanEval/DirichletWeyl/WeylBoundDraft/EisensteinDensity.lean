module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaLineOne
public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentBasics
public import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.EisensteinDensity

open Complex MeasureTheory Filter Set
open scoped Topology

noncomputable def linePoint (u : ℝ) : ℂ := 1 + I * ((2 * u : ℝ) : ℂ)

noncomputable def quadraticEisensteinDensity (u : ℝ) : ℝ :=
  if u = 0 then 0 else 1 / ‖riemannZeta (linePoint u)‖ ^ 2

theorem density_zero : quadraticEisensteinDensity 0 = 0 := by
  simp [quadraticEisensteinDensity]

theorem density_eq {u : ℝ} (hu : u ≠ 0) :
    quadraticEisensteinDensity u = 1 / ‖riemannZeta (linePoint u)‖ ^ 2 := by
  simp [quadraticEisensteinDensity, hu]

theorem density_nonneg (u : ℝ) : 0 ≤ quadraticEisensteinDensity u := by
  unfold quadraticEisensteinDensity
  split_ifs <;> positivity

theorem linePoint_ne_one {u : ℝ} (hu : u ≠ 0) : linePoint u ≠ 1 := by
  intro he
  have hi := congrArg Complex.im he
  simp [linePoint] at hi
  exact hu (by linarith)

theorem zeta_linePoint_ne_zero (u : ℝ) : riemannZeta (linePoint u) ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp [linePoint])

theorem continuous_linePoint : Continuous linePoint := by
  unfold linePoint
  fun_prop

theorem weight_le_double (u : ℝ) : eisensteinWeight u ≤ eisensteinWeight (2 * u) := by
  unfold eisensteinWeight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [sq_nonneg u]

/-- A polynomially small multiple of the regularizing weight is below the true density. -/
theorem density_lower_bound (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ,
      c * (1 + |u|) ^ (-η) * eisensteinWeight u ≤ quadraticEisensteinDensity u := by
  obtain ⟨C, hC, hbound⟩ := ZetaLineOne.regularized_zeta_line_one_bound η hη
  let D := C * (2 : ℝ) ^ η
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1 / D, by positivity, ?_⟩
  intro u
  by_cases hu : u = 0
  · subst u
    simp [density_zero, eisensteinWeight]
  have hH : 0 < 1 + |u| := by positivity
  have hHη : 0 < (1 + |u|) ^ η := Real.rpow_pos_of_pos hH _
  have hz : 0 < ‖riemannZeta (linePoint u)‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr (zeta_linePoint_ne_zero u))
  have hh : eisensteinWeight u * ‖riemannZeta (linePoint u)‖ ^ 2 ≤ D * (1 + |u|) ^ η := by
    calc
      _ ≤ eisensteinWeight (2 * u) * ‖riemannZeta (linePoint u)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (weight_le_double u) (sq_nonneg _)
      _ ≤ C * (1 + |2 * u|) ^ η := hbound (2 * u)
      _ ≤ C * (2 * (1 + |u|)) ^ η := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.rpow_le_rpow (by positivity) _ hη.le
        rw [abs_mul]
        norm_num
        linarith [abs_nonneg u]
      _ = D * (1 + |u|) ^ η := by rw [Real.mul_rpow (by norm_num) hH.le]; ring
  have he : 1 / D * (1 + |u|) ^ (-η) * eisensteinWeight u =
      eisensteinWeight u / (D * (1 + |u|) ^ η) := by
    rw [Real.rpow_neg hH.le]
    ring
  rw [he, density_eq hu]
  apply (div_le_div_iff₀ (mul_pos hD hHη) hz).2
  simpa using hh

theorem continuousAt_density_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    ContinuousAt quadraticEisensteinDensity u := by
  have hz : ContinuousAt (fun v : ℝ => riemannZeta (linePoint v)) u :=
    (differentiableAt_riemannZeta (linePoint_ne_one hu)).continuousAt.comp
      continuous_linePoint.continuousAt
  have hi : ContinuousAt (fun v : ℝ => 1 / ‖riemannZeta (linePoint v)‖ ^ 2) u :=
    continuousAt_const.div (hz.norm.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr (zeta_linePoint_ne_zero u)))
  apply hi.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hu] with v hv
  exact density_eq hv

/-- The density extends continuously by zero through the zeta pole. -/
theorem continuousAt_density_zero : ContinuousAt quadraticEisensteinDensity 0 := by
  apply continuousAt_iff_punctured_nhds.mpr
  rw [density_zero]
  have hp : Tendsto linePoint (𝓝[≠] (0 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [linePoint] using (continuous_linePoint.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact linePoint_ne_one hu
  have hr := riemannZeta_residue_one.comp hp
  have hn : Tendsto (fun u : ℝ => (2 * u) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun u : ℝ => (2 * u) ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hd := hn.div (hr.norm.pow 2) (by norm_num : ‖(1 : ℂ)‖ ^ 2 ≠ 0)
  simp only [norm_one, one_pow, zero_div] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u ≠ 0 := hu
  rw [density_eq hu']
  simp only [Pi.div_apply, Function.comp_apply, norm_mul]
  have he : ‖linePoint u - 1‖ ^ 2 = (2 * u) ^ 2 := by
    simp [linePoint, mul_pow, sq_abs]
  simp only [mul_pow, he]
  field_simp

theorem continuous_density : Continuous quadraticEisensteinDensity := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u = 0
  · subst u
    exact continuousAt_density_zero
  · exact continuousAt_density_of_ne_zero hu

theorem measurable_density : Measurable quadraticEisensteinDensity :=
  continuous_density.measurable

theorem intervalIntegrable_density (a b : ℝ) :
    IntervalIntegrable quadraticEisensteinDensity volume a b :=
  continuous_density.intervalIntegrable a b

/-- An arbitrary nonnegative continuous function can be transferred from the density to the weight. -/
theorem integral_comparison (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℝ), Continuous F →
      ∀ (a b T : ℝ), a ≤ b → 0 ≤ T →
      (∀ u ∈ Icc a b, |u| ≤ T) → (∀ u ∈ Icc a b, 0 ≤ F u) →
      (∫ u in a..b, eisensteinWeight u * F u) ≤
        C * (1 + T) ^ η * (∫ u in a..b, quadraticEisensteinDensity u * F u) := by
  obtain ⟨c, hc, hlower⟩ := density_lower_bound η hη
  refine ⟨1 / c, by positivity, ?_⟩
  intro F hF a b T hab hT hheight hnonneg
  have hHT : 0 < 1 + T := by linarith
  have hHTη : 0 < (1 + T) ^ (-η) := Real.rpow_pos_of_pos hHT _
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_const.mul (continuous_eisensteinWeight.mul hF)).intervalIntegrable a b)
    ((continuous_density.mul hF).intervalIntegrable a b)
    (fun u hu => show c * (1 + T) ^ (-η) * (eisensteinWeight u * F u) ≤
        quadraticEisensteinDensity u * F u from by
      have hp : (1 + T) ^ (-η) ≤ (1 + |u|) ^ (-η) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hheight u hu]) (by linarith)
      have hw : c * (1 + T) ^ (-η) * eisensteinWeight u ≤ quadraticEisensteinDensity u :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
          (eisensteinWeight_nonneg u)).trans (hlower u)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hw (hnonneg u hu))
  simp only [Pi.mul_apply] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have hh : (∫ u in a..b, eisensteinWeight u * F u) ≤
      (∫ u in a..b, quadraticEisensteinDensity u * F u) / (c * (1 + T) ^ (-η)) :=
    (le_div_iff₀ (mul_pos hc hHTη)).mpr (by nlinarith [hi])
  refine hh.trans_eq ?_
  rw [Real.rpow_neg hHT.le]
  field_simp

/-- Transfer a scalar density integral estimate to the moment used by the endpoint. -/
theorem weightedSixth_integral_transfer (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ q [NeZero q] (χ : DirichletCharacter ℂ q)
      (a b T A : ℝ), a ≤ b → 0 ≤ T →
      (∀ u ∈ Icc a b, |u| ≤ T) →
      (∫ u in a..b, quadraticEisensteinDensity u * ‖χ.LFunction (1 / 2 + I * u)‖ ^ 6) ≤ A →
      (∫ u in a..b, weightedSixth q χ u) ≤ C * (1 + T) ^ η * A := by
  obtain ⟨C, hC, hcomp⟩ := integral_comparison η hη
  refine ⟨C, hC, ?_⟩
  intro q hq χ a b T A hab hT hheight hA
  have hc := hcomp (fun u => ‖χ.LFunction (1 / 2 + I * u)‖ ^ 6)
    (Submission.AnalyticBasics.continuous_sixth_power χ) a b T hab hT hheight
    (fun u hu => by positivity)
  exact hc.trans (mul_le_mul_of_nonneg_left hA (by positivity))

end DirichletWeylBound.EisensteinDensity
