module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PlusFullStationary
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshWeightedMixedJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
namespace DirichletWeylBound.CoshMixedStationary
open CoshWeightedMixedJets CoshLocalizedAmplitude CoshLocalizedPlus CoshNonstationaryTail PlusFullStationary

def tailWeight (x v : ℝ) : ℂ := CoshTailAmplitudes.complement v*(Real.cos (x*Real.cosh v) : ℂ)

lemma continuous_tailWeight (x : ℝ) : Continuous (tailWeight x) :=
  CoshTailAmplitudes.contDiff_complement.continuous.mul (by fun_prop)

lemma exists_tailWeight_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ x v, ‖tailWeight x v‖ ≤ K := by
  obtain ⟨K,hK,hb⟩ := CoshTailAmplitudes.exists_complement_deriv_bound 0
  refine ⟨K,hK.le,fun x v => ?_⟩
  rw [tailWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ K*1 := mul_le_mul (hb 0 le_rfl v) (Real.abs_cos_le_one _) (by positivity) hK.le
    _ = _ := mul_one _

lemma complementaryTail_eq_weightedAmplitude {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T y₁ y₂ x : ℝ) :
    complementaryTail χ T y₁ y₂ x = (4/(Real.pi : ℂ))*(T : ℂ)^2*
      weightedAmplitude χ (tailWeight x) T y₁ y₂ := by
  unfold complementaryTail weightedAmplitude tailWeight CoshTailAmplitudes.complement
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  ring

lemma normalized_tail_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (x : ℝ) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
      (fun y₂ => iteratedDeriv l (fun y₁ => complementaryTail χ T y₁ y₂ x) y₁) y₂ =
      normalizedTail χ l m T y₁ y₂ x := by
  obtain ⟨K,hK,hb⟩ := exists_tailWeight_bound
  simp_rw [complementaryTail_eq_weightedAmplitude]
  rw [normalized_mixed_deriv_const χ l m _ (continuous_tailWeight x) hK (hb x) hT hy₁ hy₂,
    normalizedTail, normalizedAmplitude_eq_jet χ l m hT hy₁ hy₂]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  dsimp only [tailWeight]
  ring

lemma normalized_transform_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ x : ℝ} (hT : 1 ≤ T) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hx : 0 < x) :
    (y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
      (fun y₂ => iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂ =
      normalizedFull χ l m T y₁ y₂ x := by
  let w : ℝ → ℂ := fun v => (Real.cos (x*Real.cosh v) : ℂ)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hb : ∀ v, ‖w v‖ ≤ (1 : ℝ) := by
    intro v; simpa only [w,Complex.norm_real,Real.norm_eq_abs] using Real.abs_cos_le_one (x*Real.cosh v)
  have he (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      CoupledPlusInterior.transform χ T u v x = (4/(Real.pi : ℂ))*(T : ℂ)^2*weightedAmplitude χ w T u v := by
    exact PlusCoshRepresentation.transform_eq_cosh χ hT hu hv hx
  rw [iteratedDeriv_mixed_congr he l m hy₁ hy₂,
    normalized_mixed_deriv_const χ l m _ hw (by norm_num) hb hT hy₁ hy₂,
    normalizedFull, normalizedAmplitude_eq_jet χ l m hT hy₁ hy₂]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  dsimp only [w]
  ring

lemma exists_mixed_tail_bound (N l m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖(y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
        (fun y₂ => iteratedDeriv l (fun y₁ => complementaryTail χ T y₁ y₂ x) y₁) y₂‖ ≤
        C*T^(N+2)*x^(-(N : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_normalizedTail_bound N l m
  refine ⟨C,hC,fun {q} χ T y₁ y₂ x hT hy₁ hy₂ hx => ?_⟩
  rw [normalized_tail_deriv χ l m hT hy₁ hy₂ x]
  exact hb χ T y₁ y₂ x hT hy₁ hy₂ hx

lemma exists_mixed_transform_remainder (N l m : ℕ) : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1 ≤ T → 0 < y₁ → 0 < y₂ → 0 < x →
      ‖(y₁ : ℂ)^l*(y₂ : ℂ)^m*iteratedDeriv m
        (fun y₂ => iteratedDeriv l (fun y₁ => CoupledPlusInterior.transform χ T y₁ y₂ x) y₁) y₂-
          stationaryMain χ l m T y₁ y₂ x‖ ≤
        C*T^6*x^(-3/2 : ℝ)+D*T^(N+2)*x^(-(N : ℝ)) := by
  obtain ⟨C,D,hC,hD,hb⟩ := exists_normalizedFull_remainder N l m
  refine ⟨C,D,hC,hD,fun {q} χ T y₁ y₂ x hT hy₁ hy₂ hx => ?_⟩
  rw [normalized_transform_deriv χ l m hT hy₁ hy₂ hx]
  exact hb χ T y₁ y₂ x hT hy₁ hy₂ hx

end DirichletWeylBound.CoshMixedStationary
