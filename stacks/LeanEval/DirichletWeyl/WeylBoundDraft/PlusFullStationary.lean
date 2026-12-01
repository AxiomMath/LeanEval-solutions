module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshNonstationaryTail

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.PlusFullStationary
open CoshLocalizedAmplitude CoshLocalizedPlus CoshNonstationaryTail

lemma exists_transform_remainder (N : ℕ) : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖CoupledPlusInterior.transform χ T y₁ y₂ x - stationaryMain χ 0 0 T y₁ y₂ x‖ ≤
        C*T^6*x^(-3/2 : ℝ)+D*T^(N+2)*x^(-(N : ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := exists_localizedPlus_remainder 0 0
  obtain ⟨D,hD,hDb⟩ := exists_complementaryTail_bound N
  refine ⟨C,D,hC,hD,fun {q} χ T y₁ y₂ x hT hy₁ hy₂ hx => ?_⟩
  rw [transform_eq_localized_add_tail χ hT hy₁ hy₂ hx]
  calc
    _ = ‖(localizedPlus χ 0 0 T y₁ y₂ x-stationaryMain χ 0 0 T y₁ y₂ x)+
        complementaryTail χ T y₁ y₂ x‖ := by congr 1; ring
    _ ≤ ‖localizedPlus χ 0 0 T y₁ y₂ x-stationaryMain χ 0 0 T y₁ y₂ x‖+
        ‖complementaryTail χ T y₁ y₂ x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hCb χ T y₁ y₂ x hT hy₁ hy₂ hx) (hDb χ T y₁ y₂ x hT hy₁ hy₂ hx)

def normalizedFull {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T y₁ y₂ x : ℝ) : ℂ :=
  (4/(Real.pi : ℂ))*(T : ℂ)^2*∫ v in Ioi (0 : ℝ),
    normalizedAmplitude χ l m T y₁ y₂ v*(Real.cos (x*Real.cosh v) : ℂ)

lemma integrable_normalized_cosine {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (x : ℝ) :
    IntegrableOn (fun v => normalizedAmplitude χ l m T y₁ y₂ v*
      (Real.cos (x*Real.cosh v) : ℂ)) (Ioi (0 : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := PlusCoshAmplitude.exists_jet_bound 0 l m
  have hi : IntegrableOn (fun v : ℝ => C*Real.exp (-v/2)) (Ioi (0 : ℝ)) := by
    have he : (fun v : ℝ => C*Real.exp (-v/2)) = fun v => C*Real.exp ((-1/2)*v) := by
      funext v; congr 2; ring
    rw [he]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 0).const_mul C
  apply hi.mono' (((contDiff_normalizedAmplitude χ l m hT hy₁ hy₂).continuous.mul
    (by fun_prop)).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  change ‖normalizedAmplitude χ l m T y₁ y₂ v*(Real.cos (x*Real.cosh v) : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ‖normalizedAmplitude χ l m T y₁ y₂ v‖*1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_one, normalizedAmplitude_eq_jet χ l m hT hy₁ hy₂]
      simpa only [pow_zero, mul_one, abs_of_pos (show 0 < v from hv)] using hb χ T y₁ y₂ v hT hy₁ hy₂

lemma normalizedFull_eq_localized_add_tail {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (x : ℝ) :
    normalizedFull χ l m T y₁ y₂ x = localizedPlus χ l m T y₁ y₂ x+
      normalizedTail χ l m T y₁ y₂ x := by
  have hl := (integrable_local_cosine
    (contDiff_normalizedAmplitude χ l m hT hy₁ hy₂).continuous x).integrableOn (s := Ioi 0)
  have ht : IntegrableOn (fun v => CoshTailAmplitudes.complement v*
      normalizedAmplitude χ l m T y₁ y₂ v*(Real.cos (x*Real.cosh v) : ℂ)) (Ioi (0 : ℝ)) := by
    convert (integrable_normalized_cosine χ l m hT hy₁ hy₂ x).sub hl using 1
    ext v
    dsimp only [Pi.sub_apply, CoshTailAmplitudes.complement]
    ring
  rw [normalizedFull, localizedPlus, normalizedTail, ← mul_add, ← integral_add hl ht]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  dsimp only [CoshTailAmplitudes.complement]
  ring

lemma normalizedFull_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {T y₁ y₂ x : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    normalizedFull χ 0 0 T y₁ y₂ x = CoupledPlusInterior.transform χ T y₁ y₂ x := by
  rw [normalizedFull_eq_localized_add_tail χ 0 0 hT hy₁ hy₂ x, normalizedTail_zero,
    transform_eq_localized_add_tail χ hT hy₁ hy₂ hx]

lemma exists_normalizedFull_remainder (N l m : ℕ) : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖normalizedFull χ l m T y₁ y₂ x-stationaryMain χ l m T y₁ y₂ x‖ ≤
        C*T^6*x^(-3/2 : ℝ)+D*T^(N+2)*x^(-(N : ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := exists_localizedPlus_remainder l m
  obtain ⟨D,hD,hDb⟩ := exists_normalizedTail_bound N l m
  refine ⟨C,D,hC,hD,fun {q} χ T y₁ y₂ x hT hy₁ hy₂ hx => ?_⟩
  rw [normalizedFull_eq_localized_add_tail χ l m hT hy₁ hy₂ x]
  calc
    _ = ‖(localizedPlus χ l m T y₁ y₂ x-stationaryMain χ l m T y₁ y₂ x)+
        normalizedTail χ l m T y₁ y₂ x‖ := by congr 1; ring
    _ ≤ ‖localizedPlus χ l m T y₁ y₂ x-stationaryMain χ l m T y₁ y₂ x‖+
        ‖normalizedTail χ l m T y₁ y₂ x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hCb χ T y₁ y₂ x hT hy₁ hy₂ hx) (hDb χ T y₁ y₂ x hT hy₁ hy₂ hx)

end DirichletWeylBound.PlusFullStationary
