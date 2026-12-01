module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusCoshRepresentation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLocalizedAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLocalizedCosine

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff FourierTransform
namespace DirichletWeylBound.CoshLocalizedPlus
open CoshNormalForm CoshLocalizedBounds CoshLocalizedAmplitude CoshLocalizedCosine

lemma normalizedAmplitude_even {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (v : ℝ) :
    normalizedAmplitude χ l m T y₁ y₂ (-v) = normalizedAmplitude χ l m T y₁ y₂ v := by
  rw [normalizedAmplitude_eq_jet χ l m hT hy₁ hy₂]
  simpa only [pow_zero, one_mul] using PlusCoshAmplitude.jet_neg χ 0 l m T y₁ y₂ v

lemma integrable_local_cosine {g : ℝ → ℂ} (hg : Continuous g) (x : ℝ) :
    Integrable (fun v : ℝ => (cutoff v : ℂ) * g v * (Real.cos (x*Real.cosh v) : ℂ)) := by
  have hc : Continuous (fun v : ℝ => (cutoff v : ℂ) * g v * (Real.cos (x*Real.cosh v) : ℂ)) :=
    ((Complex.continuous_ofReal.comp cutoff.continuous).mul hg).mul (by fun_prop)
  have hs : HasCompactSupport (fun v : ℝ => (cutoff v : ℂ)) :=
    cutoff.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  exact hc.integrable_of_hasCompactSupport hs.mul_right.mul_right

def localizedPlus {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T y₁ y₂ x : ℝ) : ℂ :=
  (4/(Real.pi : ℂ)) * (T : ℂ)^2 * ∫ v in Ioi (0 : ℝ),
    (cutoff v : ℂ) * normalizedAmplitude χ l m T y₁ y₂ v * (Real.cos (x*Real.cosh v) : ℂ)

lemma localizedPlus_eq_full {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (x : ℝ) :
    localizedPlus χ l m T y₁ y₂ x = (2/(Real.pi : ℂ)) * (T : ℂ)^2 *
      ∫ v : ℝ, (cutoff v : ℂ) * normalizedAmplitude χ l m T y₁ y₂ v *
        (Real.cos (x*Real.cosh v) : ℂ) := by
  have h := integral_even_eq_two_Ioi
    (integrable_local_cosine (contDiff_normalizedAmplitude χ l m hT hy₁ hy₂).continuous x)
    (fun v => by rw [cutoff_even, normalizedAmplitude_even χ l m hT hy₁ hy₂, Real.cosh_neg])
  rw [h, localizedPlus]
  ring

def stationaryMain {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T y₁ y₂ x : ℝ) : ℂ :=
  (2/(Real.pi : ℂ)) * (T : ℂ)^2 *
    ((Real.sqrt (2*Real.pi/x) : ℂ) * (Real.cos (x+Real.pi/4) : ℂ) *
      normalizedAmplitude χ l m T y₁ y₂ 0)

lemma exists_localizedPlus_remainder (l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
        ‖localizedPlus χ l m T y₁ y₂ x - stationaryMain χ l m T y₁ y₂ x‖ ≤
          C * T ^ 6 * x ^ (-3/2 : ℝ) := by
  obtain ⟨A, hA, hAb⟩ := exists_cosine_bound
  obtain ⟨B, hB, hBb⟩ := exists_normalized_deriv_bound l m
  refine ⟨(2/Real.pi)*A*B, by positivity, fun {q} χ T y₁ y₂ x hT hy₁ hy₂ hx => ?_⟩
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT
  rw [localizedPlus_eq_full χ l m hT hy₁ hy₂ x, stationaryMain, ← mul_sub, norm_mul]
  have hn : ‖(2/(Real.pi : ℂ)) * (T : ℂ)^2‖ = (2/Real.pi)*T^2 := by
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hT0, abs_of_pos Real.pi_pos]
    norm_num
  rw [hn]
  have h := hAb _ (contDiff_normalizedAmplitude χ l m hT hy₁ hy₂) (B*T^4)
    (by positivity) (hBb χ T y₁ y₂ hT hy₁ hy₂) x hx
  calc
    _ ≤ ((2/Real.pi)*T^2) * (A*(B*T^4)*x^(-3/2 : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

def complementaryTail {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ) : ℂ :=
  (4/(Real.pi : ℂ)) * (T : ℂ)^2 * ∫ v in Ioi (0 : ℝ),
    (1-(cutoff v : ℂ)) * PlusCoshAmplitude.amplitude χ T y₁ y₂ v * (Real.cos (x*Real.cosh v) : ℂ)

lemma integrableOn_cosh_amplitude {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (x : ℝ) :
    IntegrableOn (fun v : ℝ => PlusCoshAmplitude.amplitude χ T y₁ y₂ v *
      (Real.cos (x*Real.cosh v) : ℂ)) (Ioi 0) := by
  have hi := PlusCoshAmplitude.integrableOn_amplitude χ hT hy₁ hy₂
  apply hi.norm.mono' (((PlusCoshAmplitude.contDiff_amplitude χ hT hy₁ hy₂).continuous.mul
    (by fun_prop)).aestronglyMeasurable.restrict)
  exact Eventually.of_forall (fun v => by
    change ‖PlusCoshAmplitude.amplitude χ T y₁ y₂ v * (Real.cos (x*Real.cosh v) : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)).trans_eq (mul_one _))

lemma transform_eq_localized_add_tail {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T y₁ y₂ x : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    CoupledPlusInterior.transform χ T y₁ y₂ x = localizedPlus χ 0 0 T y₁ y₂ x +
      complementaryTail χ T y₁ y₂ x := by
  rw [PlusCoshRepresentation.transform_eq_cosh χ hT hy₁ hy₂ hx, localizedPlus, complementaryTail]
  simp only [normalizedAmplitude_zero]
  have hl := (integrable_local_cosine
    (PlusCoshAmplitude.contDiff_amplitude χ hT hy₁ hy₂).continuous x).integrableOn (s := Ioi 0)
  have ht : IntegrableOn (fun v : ℝ => (1-(cutoff v : ℂ)) *
      PlusCoshAmplitude.amplitude χ T y₁ y₂ v * (Real.cos (x*Real.cosh v) : ℂ)) (Ioi 0) := by
    convert (integrableOn_cosh_amplitude χ hT hy₁ hy₂ x).sub hl using 1
    ext v
    dsimp only [Pi.sub_apply]
    ring
  rw [← mul_add, ← integral_add hl ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  ring

lemma exists_transform_minus_tail_remainder : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖CoupledPlusInterior.transform χ T y₁ y₂ x - complementaryTail χ T y₁ y₂ x -
          stationaryMain χ 0 0 T y₁ y₂ x‖ ≤ C * T^6 * x^(-3/2 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := exists_localizedPlus_remainder 0 0
  refine ⟨C, hC, fun {q} χ T y₁ y₂ x hT hy₁ hy₂ hx => ?_⟩
  rw [transform_eq_localized_add_tail χ hT hy₁ hy₂ hx, add_sub_cancel_right]
  exact hb χ T y₁ y₂ x hT hy₁ hy₂ hx

end DirichletWeylBound.CoshLocalizedPlus
