module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhOuterCutoff
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhOuterAmplitude

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhOuterIntegral
open AdmissibleShortSinhPartition

/-- The literal one-sign outer physical-v remainder, before any spectral projection. -/
def term {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ σ X R : ℝ)(m : Fin 3→ℝ) : ℂ :=
  ∫v : ℝ,SinhOuterCutoff.weight v*retained χ T Δ Y₁ Y₂ σ X R m v

lemma integrable {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(σ X R : ℝ)(m : Fin 3→ℝ) :
    Integrable (fun v : ℝ=>SinhOuterCutoff.weight v*retained χ T Δ Y₁ Y₂ σ X R m v) :=
  (integrable_retained χ hΔ hDT hY₁ hY₂ σ X R m).bdd_mul
    SinhOuterCutoff.smooth.continuous.aestronglyMeasurable (Filter.Eventually.of_forall SinhOuterCutoff.norm_le)

/-- The exact original unit prefactor and both original spatial signs. -/
def unit {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X R : ℝ)(m : Fin 3→ℝ) : ℂ :=
  ((Δ*T/Real.pi:ℝ):ℂ)*(term χ T Δ Y₁ Y₂ 1 X R m+term χ T Δ Y₁ Y₂ (-1) X R m)

theorem exists_term_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ σ X R : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ →
      ‖term χ T Δ Y₁ Y₂ σ X R m‖≤C/Δ/(1+Δ/2)^N := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortSinhOuterAmplitude.exists_retained_bound (N+2)
  obtain ⟨D,hD,hd⟩ := SinhOuterCutoff.exists_bound N
  refine ⟨D*C,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ σ X R m hΔ hDT hY₁ hY₂
  exact hd _ Δ C (by linarith only [hΔ]) hC.le (fun v=>hc χ T Δ Y₁ Y₂ σ X R m v hΔ hDT hY₁ hY₂)

/-- True outer-v unit mass has arbitrary width savings, uniformly original X, R and frequencies. -/
theorem exists_unit_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X R : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ →
      ‖unit χ T Δ Y₁ Y₂ X R m‖≤C*T/(1+Δ/2)^N := by
  obtain ⟨C,hC,hb⟩ := exists_term_bound N
  refine ⟨2*C/Real.pi,by positivity,?_⟩
  intro q χ T Δ Y₁ Y₂ X R m hΔ hDT hY₁ hY₂
  have hΔ0 : 0<Δ := by linarith only [hΔ]
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  rw [unit,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<Δ*T/Real.pi)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (hb χ T Δ Y₁ Y₂ 1 X R m hΔ hDT hY₁ hY₂)
    (hb χ T Δ Y₁ Y₂ (-1) X R m hΔ hDT hY₁ hY₂)) (by positivity)).trans_eq
  field_simp
  norm_num

end DirichletWeylBound.AdmissibleShortSinhOuterIntegral
