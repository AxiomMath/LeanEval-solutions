module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BandCurvatureEnvelope
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellDensitySupport

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellDensityEnvelope
open AdmissibleShortSinhShellSupport GaussianTransverseChart

/-- Pointwise arbitrary-order y decay of every genuine transverse density jet, at the
actual scale H=Tr. Original theta and moving height cutoffs remove local support assumptions. -/
theorem exists_bound (M N J j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R y : ℝ)
      (a : Fin 3→ℝ)(z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r →
      ‖iteratedFDeriv ℝ J (SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt (T*r)/(1+|y|/(T*r))^N := by
  obtain ⟨K,hK,hb⟩ := SinhShellTransverseDensity.exists_bound
  obtain ⟨C₁,hC₁,h₁⟩ := hb M (N+1) J j l m
  obtain ⟨C₂,hC₂,h₂⟩ := SinhShellDensityCurvature.exists_bound M J j l m
  obtain ⟨D,hD,hd⟩ := BandCurvatureEnvelope.exists_bound hK N
  let B := C₁+C₂
  have hB : 0<B := add_pos hC₁ hC₂
  have hCB₁ : C₁≤B := le_add_of_nonneg_right hC₂.le
  have hCB₂ : C₂≤B := le_add_of_nonneg_left hC₁.le
  refine ⟨D*B,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hr hr1 hR hTr
  by_cases ha : scaled a z∈parameterBox
  · by_cases hH : R/2≤Real.exp (u+z 3)
    · have hL : 2≤Real.exp (u+z 3) := by linarith only [hR,hH]
      let A := B*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M
      let f := fun y : ℝ=>iteratedFDeriv ℝ J
        (SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z
      have hoff (v : ℝ)(hv : K*|v|≤T*r ∨ 4*K*(T*r)≤|v|) :
          ‖f v‖≤A/(T*r+|v|)^(N+1) := by
        have ho : K*|v|≤T*r ∨ 4*K*T*r≤|v| ∨ 0≤b*v := by
          rcases hv with hv|hv
          · exact .inl hv
          · exact .inr (.inl (by simpa only [mul_assoc] using hv))
        apply (h₁ χ σ s T Δ b Y₁ Y₂ u r R v a z hσ hs hΔ hDT hbt hL hr hr1 ha ho).trans
        dsimp [A]
        gcongr
      have hcurv (v : ℝ)(hv : v≠0) : ‖f v‖≤A/Real.sqrt |v| := by
        apply (h₂ χ σ s T Δ b Y₁ Y₂ u r R v a z hσ hs hΔ hDT hbt hL hr hr1 ha hv).trans
        dsimp [A]
        gcongr
      have hh := hd hTr (by dsimp [A];positivity : 0≤A) hoff hcurv y
      exact hh.trans_eq (by dsimp [A];ring)
    · rw [SinhShellDensitySupport.jet_zero_of_height χ J j l m σ s T Δ b Y₁ Y₂ u r y
        (by linarith only [hR] : 0<R) a z (lt_of_not_ge hH),norm_zero]
      positivity
  · rw [SinhShellDensitySupport.jet_zero_of_parameters χ J j l m σ s T Δ b Y₁ Y₂ u R y hr hr1 a z ha,norm_zero]
    positivity

end DirichletWeylBound.SinhShellDensityEnvelope
