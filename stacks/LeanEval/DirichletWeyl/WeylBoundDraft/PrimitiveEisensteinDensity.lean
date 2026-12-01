module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharacterLineOne
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinCharacterData
public import LeanEval.DirichletWeyl.WeylBoundDraft.Cases

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.PrimitiveEisensteinDensity

open Complex MeasureTheory Set EisensteinDensity

noncomputable def scalarDensity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) : ℝ := by
  classical
  exact if χ = 1 ∧ u = 0 then 0 else 1 / ‖χ.LFunction (linePoint u)‖ ^ 2

theorem density_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) :
    0 ≤ scalarDensity χ u := by
  unfold scalarDensity
  split_ifs <;> positivity

theorem density_eq_nonprincipal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (u : ℝ) :
    scalarDensity χ u = 1 / ‖χ.LFunction (linePoint u)‖ ^ 2 := by
  simp [scalarDensity, hχ]

theorem density_eq_quadratic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (hχ : χ = 1) : scalarDensity χ = quadraticEisensteinDensity := by
  have hq := modulus_eq_one_of_primitive_principal hprim hχ
  subst q
  funext u
  simp only [scalarDensity, hχ, true_and, quadraticEisensteinDensity,
    DirichletCharacter.LFunction_modOne_eq]

theorem linePoint_LFunction_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (u : ℝ) : χ.LFunction (linePoint u) ≠ 0 :=
  χ.LFunction_ne_zero_of_re_eq_one (by simp [linePoint]) (Or.inl hχ)

/-- A conductor-uniform upper bound for the squared nonprincipal denominator. -/
theorem nonprincipal_denominator_bound (η : ℝ) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ u : ℝ, ‖χ.LFunction (linePoint u)‖ ^ 2 ≤ D * ((q : ℝ) * (1 + |u|)) ^ η := by
  obtain ⟨C, hC, hbound⟩ := CharacterLineOne.character_line_one_bound (η / 2) (by positivity)
  refine ⟨(C * (2 : ℝ) ^ (η / 2)) ^ 2, by positivity, ?_⟩
  intro q _ χ hχ u
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hQ : 0 < (q : ℝ) * (1 + |u|) := by positivity
  have hB : ‖χ.LFunction (linePoint u)‖ ≤
      (C * (2 : ℝ) ^ (η / 2)) * ((q : ℝ) * (1 + |u|)) ^ (η / 2) := by
    calc
      _ ≤ C * ((q : ℝ) * (1 + |2 * u|)) ^ (η / 2) := hbound q χ hχ (2 * u)
      _ ≤ C * (2 * ((q : ℝ) * (1 + |u|))) ^ (η / 2) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.rpow_le_rpow (by positivity) _ (by positivity)
        rw [abs_mul]
        norm_num
        nlinarith [mul_nonneg hq.le (abs_nonneg u)]
      _ = _ := by rw [Real.mul_rpow (by norm_num) hQ.le]; ring
  have hp : (((q : ℝ) * (1 + |u|)) ^ (η / 2)) ^ 2 = ((q : ℝ) * (1 + |u|)) ^ η := by
    rw [← Real.rpow_mul_natCast hQ.le]
    congr 1
    ring
  calc
    _ ≤ ((C * (2 : ℝ) ^ (η / 2)) * ((q : ℝ) * (1 + |u|)) ^ (η / 2)) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hB
    _ = _ := by rw [mul_pow, hp]

/-- A uniform polynomially small multiple of the regularizing weight is below the density. -/
theorem density_lower_bound (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ u : ℝ, c * ((q : ℝ) * (1 + |u|)) ^ (-η) * eisensteinWeight u ≤ scalarDensity χ u := by
  obtain ⟨D, hD, hden⟩ := nonprincipal_denominator_bound η hη
  obtain ⟨cZ, hcZ, hZ⟩ := EisensteinDensity.density_lower_bound η hη
  refine ⟨min cZ (1 / D), lt_min hcZ (by positivity), ?_⟩
  intro q _ χ hprim u
  by_cases hχ : χ = 1
  · have hq := modulus_eq_one_of_primitive_principal hprim hχ
    have he := density_eq_quadratic χ hprim hχ
    subst q
    rw [he]
    simp only [Nat.cast_one, one_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left cZ (1 / D)) (by positivity))
      (eisensteinWeight_nonneg u)).trans (hZ u)
  · have hQ : 0 < (q : ℝ) * (1 + |u|) := by have := NeZero.pos q; positivity
    have hz : 0 < ‖χ.LFunction (linePoint u)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (linePoint_LFunction_ne_zero χ hχ u))
    calc
      _ ≤ min cZ (1 / D) * ((q : ℝ) * (1 + |u|)) ^ (-η) :=
        mul_le_of_le_one_right (by positivity) (eisensteinWeight_le_one u)
      _ ≤ (1 / D) * ((q : ℝ) * (1 + |u|)) ^ (-η) :=
        mul_le_mul_of_nonneg_right (min_le_right cZ (1 / D)) (by positivity)
      _ = 1 / (D * ((q : ℝ) * (1 + |u|)) ^ η) := by rw [Real.rpow_neg hQ.le]; ring
      _ ≤ 1 / ‖χ.LFunction (linePoint u)‖ ^ 2 := one_div_le_one_div_of_le hz (hden q χ hχ u)
      _ = _ := (density_eq_nonprincipal χ hχ u).symm

/-- Continuity includes the primitive principal density's extension at its pole. -/
theorem continuous_density {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) : Continuous (scalarDensity χ) := by
  by_cases hχ : χ = 1
  · rw [density_eq_quadratic χ hprim hχ]
    exact EisensteinDensity.continuous_density
  · have he : scalarDensity χ = fun u => 1 / ‖χ.LFunction (linePoint u)‖ ^ 2 := by
      funext u
      exact density_eq_nonprincipal χ hχ u
    rw [he]
    have hc : Continuous (fun u => χ.LFunction (linePoint u)) :=
      (DirichletCharacter.differentiable_LFunction hχ).continuous.comp continuous_linePoint
    exact continuous_const.div (hc.norm.pow 2)
      (fun u => pow_ne_zero _ (norm_ne_zero_iff.mpr (linePoint_LFunction_ne_zero χ hχ u)))

theorem measurable_density {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) : Measurable (scalarDensity χ) := (continuous_density χ hprim).measurable

theorem intervalIntegrable_density {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hprim : χ.IsPrimitive) (a b : ℝ) : IntervalIntegrable (scalarDensity χ) volume a b :=
  (continuous_density χ hprim).intervalIntegrable a b

/-- A general comparison principle for continuous densities with a pointwise lower bound. -/
theorem integral_comparison_of_lower {q : ℕ} [NeZero q] {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (d : ℝ → ℝ) (hd : Continuous d)
    (hlower : ∀ u : ℝ, c * ((q : ℝ) * (1 + |u|)) ^ (-η) * eisensteinWeight u ≤ d u)
    (F : ℝ → ℝ) (hF : Continuous F) (a b T : ℝ) (hab : a ≤ b) (hT : 0 ≤ T)
    (hheight : ∀ u ∈ Icc a b, |u| ≤ T) (hnonneg : ∀ u ∈ Icc a b, 0 ≤ F u) :
    (∫ u in a..b, eisensteinWeight u * F u) ≤
      (1 / c) * ((q : ℝ) * (1 + T)) ^ η * (∫ u in a..b, d u * F u) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hQT : 0 < (q : ℝ) * (1 + T) := by positivity
  have hQTη : 0 < ((q : ℝ) * (1 + T)) ^ (-η) := Real.rpow_pos_of_pos hQT _
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab
    ((continuous_const.mul (continuous_eisensteinWeight.mul hF)).intervalIntegrable a b)
    ((hd.mul hF).intervalIntegrable a b)
    (fun u hu => show c * ((q : ℝ) * (1 + T)) ^ (-η) * (eisensteinWeight u * F u) ≤ d u * F u from by
      have hp : ((q : ℝ) * (1 + T)) ^ (-η) ≤ ((q : ℝ) * (1 + |u|)) ^ (-η) := by
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
        exact mul_le_mul_of_nonneg_left (by linarith [hheight u hu]) hq.le
      have hw : c * ((q : ℝ) * (1 + T)) ^ (-η) * eisensteinWeight u ≤ d u :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
          (eisensteinWeight_nonneg u)).trans (hlower u)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hw (hnonneg u hu))
  simp only [Pi.mul_apply] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have hh : (∫ u in a..b, eisensteinWeight u * F u) ≤
      (∫ u in a..b, d u * F u) / (c * ((q : ℝ) * (1 + T)) ^ (-η)) :=
    (le_div_iff₀ (mul_pos hc hQTη)).mpr (by nlinarith [hi])
  refine hh.trans_eq ?_
  rw [Real.rpow_neg hQT.le]
  field_simp

/-- Uniform integral comparison for every primitive scalar character density. -/
theorem integral_comparison (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (F : ℝ → ℝ), Continuous F → ∀ (a b T : ℝ), a ≤ b → 0 ≤ T →
      (∀ u ∈ Icc a b, |u| ≤ T) → (∀ u ∈ Icc a b, 0 ≤ F u) →
      (∫ u in a..b, eisensteinWeight u * F u) ≤
        C * ((q : ℝ) * (1 + T)) ^ η * (∫ u in a..b, scalarDensity χ u * F u) := by
  obtain ⟨c, hc, hlower⟩ := density_lower_bound η hη
  refine ⟨1 / c, by positivity, ?_⟩
  intro q _ χ hprim F hF a b T hab hT hheight hnonneg
  exact integral_comparison_of_lower hη hc (scalarDensity χ) (continuous_density χ hprim)
    (hlower q χ hprim) F hF a b T hab hT hheight hnonneg

/-- Transfer any scalar-density sixth-moment estimate to the endpoint's weighted moment. -/
theorem weightedSixth_integral_transfer (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r), ψ.IsPrimitive →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (a b T A : ℝ), a ≤ b → 0 ≤ T →
      (∀ u ∈ Icc a b, |u| ≤ T) →
      (∫ u in a..b, scalarDensity ψ u * ‖χ.LFunction (1 / 2 + I * u)‖ ^ 6) ≤ A →
      (∫ u in a..b, weightedSixth q χ u) ≤ C * ((r : ℝ) * (1 + T)) ^ η * A := by
  obtain ⟨C, hC, hcomp⟩ := integral_comparison η hη
  refine ⟨C, hC, ?_⟩
  intro r _ ψ hψ q _ χ a b T A hab hT hheight hA
  have hc := hcomp r ψ hψ (fun u => ‖χ.LFunction (1 / 2 + I * u)‖ ^ 6)
    (Submission.AnalyticBasics.continuous_sixth_power χ) a b T hab hT hheight (fun u _ => by positivity)
  exact hc.trans (mul_le_mul_of_nonneg_left hA (by positivity))

/-- Density attached to the actual primitive character inducing the selected square. -/
noncomputable def selectedDensity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℝ → ℝ := by
  letI : NeZero (χ ^ 2).conductor := ⟨EisensteinCharacterData.inducing_conductor_ne_zero χ⟩
  exact scalarDensity (EisensteinCharacterData.inducingCharacter χ)

theorem selected_density_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) :
    0 ≤ selectedDensity χ u := by
  let : NeZero (χ ^ 2).conductor := ⟨EisensteinCharacterData.inducing_conductor_ne_zero χ⟩
  exact density_nonneg _ u

theorem continuous_selected_density {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (selectedDensity χ) := by
  let : NeZero (χ ^ 2).conductor := ⟨EisensteinCharacterData.inducing_conductor_ne_zero χ⟩
  exact continuous_density _ (EisensteinCharacterData.inducing_isPrimitive χ)

theorem intervalIntegrable_selected_density {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℝ) :
    IntervalIntegrable (selectedDensity χ) volume a b :=
  (continuous_selected_density χ).intervalIntegrable a b

theorem selected_density_lower_bound (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ),
      c * ((q : ℝ) * (1 + |u|)) ^ (-η) * eisensteinWeight u ≤ selectedDensity χ u := by
  obtain ⟨c, hc, hlower⟩ := density_lower_bound η hη
  refine ⟨c, hc, ?_⟩
  intro q _ χ u
  let : NeZero (χ ^ 2).conductor := ⟨EisensteinCharacterData.inducing_conductor_ne_zero χ⟩
  have hrq : ((χ ^ 2).conductor : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos q) (EisensteinCharacterData.inducing_conductor_dvd χ)
  have hr : (0 : ℝ) < (χ ^ 2).conductor := by
    have hh : 0 < (χ ^ 2).conductor := NeZero.pos _
    exact_mod_cast hh
  have hp : ((q : ℝ) * (1 + |u|)) ^ (-η) ≤
      (((χ ^ 2).conductor : ℝ) * (1 + |u|)) ^ (-η) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul_of_nonneg_right hrq (by positivity)) (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
    (eisensteinWeight_nonneg u)).trans
    (hlower (χ ^ 2).conductor (EisensteinCharacterData.inducingCharacter χ)
      (EisensteinCharacterData.inducing_isPrimitive χ) u)

/-- A concrete weighted-sixth transfer for the selected inducing character. -/
theorem selected_weightedSixth_transfer (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (a b T A : ℝ), a ≤ b → 0 ≤ T → (∀ u ∈ Icc a b, |u| ≤ T) →
      (∫ u in a..b, selectedDensity χ u * ‖χ.LFunction (1 / 2 + I * u)‖ ^ 6) ≤ A →
      (∫ u in a..b, weightedSixth q χ u) ≤ C * ((q : ℝ) * (1 + T)) ^ η * A := by
  obtain ⟨c, hc, hlower⟩ := selected_density_lower_bound η hη
  refine ⟨1 / c, by positivity, ?_⟩
  intro q _ χ a b T A hab hT hheight hA
  have hh := integral_comparison_of_lower hη hc (selectedDensity χ) (continuous_selected_density χ)
    (hlower q χ) (fun u => ‖χ.LFunction (1 / 2 + I * u)‖ ^ 6)
    (Submission.AnalyticBasics.continuous_sixth_power χ) a b T hab hT hheight (fun u _ => by positivity)
  exact hh.trans (mul_le_mul_of_nonneg_left hA (by positivity))

end DirichletWeylBound.PrimitiveEisensteinDensity

