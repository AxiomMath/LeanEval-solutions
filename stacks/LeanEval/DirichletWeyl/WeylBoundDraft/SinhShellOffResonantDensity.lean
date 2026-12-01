module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellDensitySupport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellOffResonantDensity
open AdmissibleShortSinhShellSupport GaussianTransverseChart

/-- Genuine nonstationary saving in the untouched small-y and upper-y regions,
globalized using the actual theta and moving-height support of the original sinh shell.
The spectral threshold is independent of all requested derivative and decay orders. -/
theorem exists_bound : ∃K : ℝ,1≤K ∧ ∀M N J j l m : ℕ,∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R y : ℝ)
      (a : Fin 3→ℝ)(z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R →
      (K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
      ‖iteratedFDeriv ℝ J (SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N := by
  obtain ⟨K,hK,hb⟩ := SinhShellTransverseDensity.exists_bound
  refine ⟨K,hK,?_⟩
  intro M N J j l m
  obtain ⟨C,hC,hc⟩ := hb M N J j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hr hr1 hR hoff
  have hT0 : 0<T := by nlinarith only [hΔ,hDT]
  by_cases ha : scaled a z∈parameterBox
  · by_cases hH : R/2≤Real.exp (u+z 3)
    · exact hc χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt
        (by linarith only [hR,hH]) hr hr1 ha hoff
    · rw [SinhShellDensitySupport.jet_zero_of_height χ J j l m σ s T Δ b Y₁ Y₂ u r y
        (by linarith only [hR] : 0<R) a z (lt_of_not_ge hH),norm_zero]
      positivity
  · rw [SinhShellDensitySupport.jet_zero_of_parameters χ J j l m σ s T Δ b Y₁ Y₂ u R y hr hr1 a z ha,norm_zero]
    positivity

end DirichletWeylBound.SinhShellOffResonantDensity
