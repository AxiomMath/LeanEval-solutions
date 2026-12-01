module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhOuterIntegral
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhSymmetry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhInwardIntegral
open AdmissibleShortSinhPartition SinhDyadicMass

/-- A literal shell of the original positive-v retained integrand. -/
def shell {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ σ X R r : ℝ)(m : Fin 3→ℝ) : ℂ :=
  ∫v : ℝ,SinhShellCutoff.window (v/r)*retained χ T Δ Y₁ Y₂ σ X R m v

lemma integrable_shell {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(σ X R r : ℝ)(m : Fin 3→ℝ) :
    Integrable (fun v : ℝ=>SinhShellCutoff.window (v/r)*retained χ T Δ Y₁ Y₂ σ X R m v) :=
  (integrable_retained χ hΔ hDT hY₁ hY₂ σ X R m).bdd_mul
    (SinhShellCutoff.smooth_window.continuous.comp (continuous_id.div_const r)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun v=>SinhShellCutoff.norm_window (v/r)))

lemma window_zero {r v : ℝ}(hr : 0<r)(hv : v≤0) : SinhShellCutoff.window (v/r)=0 := by
  by_contra hn
  have hh := (SinhShellCutoff.support_window hn).1
  have hl : v/r≤0 := div_nonpos_of_nonpos_of_nonneg hv hr.le
  linarith only [hh,hl]

lemma shell_half {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ σ X R : ℝ){r : ℝ}
    (hr : 0<r)(m : Fin 3→ℝ) :
    (∫v in Ioi (0:ℝ),SinhShellCutoff.window (v/r)*retained χ T Δ Y₁ Y₂ σ X R m v)=
      shell χ T Δ Y₁ Y₂ σ X R r m := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  rw [window_zero hr (le_of_not_gt hv),zero_mul]

lemma outer_half {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ σ X R : ℝ)(m : Fin 3→ℝ) :
    (∫v in Ioi (0:ℝ),SinhOuterCutoff.weight v*retained χ T Δ Y₁ Y₂ σ X R m v)=
      AdmissibleShortSinhOuterIntegral.term χ T Δ Y₁ Y₂ σ X R m := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro v hv
  rw [SinhOuterCutoff.zero (by have h : v≤0 := le_of_not_gt hv;linarith only [h]),zero_mul]

/-- Integrating the exact original inward partition leaves its actual outer term visible. -/
theorem retained_half_split {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ X R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hX : 0<X)(hR : 0<R)
    (σ : ℝ)(m : Fin 3→ℝ)(N : ℕ)(hN : 2*X*radius N≤R) :
    (∫v in Ioi (0:ℝ),retained χ T Δ Y₁ Y₂ σ X R m v)=
      AdmissibleShortSinhOuterIntegral.term χ T Δ Y₁ Y₂ σ X R m+
        ∑n∈Finset.range N,shell χ T Δ Y₁ Y₂ σ X R (radius n) m := by
  have he : (∫v in Ioi (0:ℝ),retained χ T Δ Y₁ Y₂ σ X R m v)=
      ∫v in Ioi (0:ℝ),SinhOuterCutoff.weight v*retained χ T Δ Y₁ Y₂ σ X R m v+
        ∑n∈Finset.range N,SinhShellCutoff.window (v/radius n)*retained χ T Δ Y₁ Y₂ σ X R m v := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    exact SinhInwardPartition.retained_split χ T Δ Y₁ Y₂ σ hX hR m N hN (le_of_lt hv)
  rw [he,integral_add (AdmissibleShortSinhOuterIntegral.integrable χ hΔ hDT hY₁ hY₂ σ X R m).integrableOn
    (integrable_finsetSum _ (fun n _=>(integrable_shell χ hΔ hDT hY₁ hY₂ σ X R (radius n) m).integrableOn)),
    integral_finsetSum _ (fun n _=>(integrable_shell χ hΔ hDT hY₁ hY₂ σ X R (radius n) m).integrableOn),outer_half]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  exact shell_half χ T Δ Y₁ Y₂ σ X R (radius_pos n) m

/-- Both original signs and the exact Delta*T/pi prefactor in one original shell. -/
def unitShell {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ X R r : ℝ)(m : Fin 3→ℝ) : ℂ :=
  ((Δ*T/Real.pi:ℝ):ℂ)*(shell χ T Δ Y₁ Y₂ 1 X R r m+shell χ T Δ Y₁ Y₂ (-1) X R r m)

/-- Exact full retained unit equals finite inward shells and its genuine outer-v unit. -/
theorem unit_split {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ X R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hX : 0<X)(hR : 0<R)
    (m : Fin 3→ℝ)(N : ℕ)(hN : 2*X*radius N≤R) :
    unitRetained χ T Δ Y₁ Y₂ X R m=AdmissibleShortSinhOuterIntegral.unit χ T Δ Y₁ Y₂ X R m+
      ∑n∈Finset.range N,unitShell χ T Δ Y₁ Y₂ X R (radius n) m := by
  rw [AdmissibleShortSinhSymmetry.unitRetained_half χ hΔ hDT hY₁ hY₂,
    integral_add (integrable_retained χ hΔ hDT hY₁ hY₂ 1 X R m).integrableOn
      (integrable_retained χ hΔ hDT hY₁ hY₂ (-1) X R m).integrableOn,
    retained_half_split χ hΔ hDT hY₁ hY₂ hX hR 1 m N hN,
    retained_half_split χ hΔ hDT hY₁ hY₂ hX hR (-1) m N hN]
  simp only [unitShell,AdmissibleShortSinhOuterIntegral.unit,Complex.ofReal_div,Complex.ofReal_mul,
    mul_add,Finset.sum_add_distrib,←Finset.mul_sum]
  ring

/-- One depth works for all original resonance-scale heights, without replacing R. -/
theorem exists_uniform_depth {T R : ℝ}(hT : 0<T)(hR : 0<R) : ∃N : ℕ,∀X : ℝ,0<X → X≤16*T →
    2*X*radius N≤R := by
  obtain ⟨N,hN⟩ := SinhDyadicMass.exists_depth (X:=16*T) (mul_pos (by norm_num) hT) hR
  refine ⟨N,?_⟩
  intro X _ hX
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) (radius_pos N).le).trans hN

end DirichletWeylBound.SinhInwardIntegral
