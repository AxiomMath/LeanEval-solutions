module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhLocalizedFrequencyMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellDensityFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellDensityCurvature

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellDensityMass
open AdmissibleShortSinhShellSupport GaussianTransverseChart SinhShellTransverseDensity

/-- True Mellin-frequency mass of every genuine transverse derivative of the original MINUS shell
when T*r>=1. All original moving-cutoff, Gaussian decay and physical shell scales are retained. -/
theorem exists_bound (M J j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R : ℝ)
      (a : Fin 3→ℝ)(z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤Real.exp (u+z 3) →
      0<r → r≤1/2 → scaled a z∈parameterBox → 1≤T*r →
      Integrable (fun y : ℝ=>iteratedFDeriv ℝ J (density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z) ∧
      (∫y : ℝ,‖iteratedFDeriv ℝ J (density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖)≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r) := by
  obtain ⟨K,hK,hn⟩ := SinhShellTransverseDensity.exists_bound
  obtain ⟨B,hB,hb⟩ := hn M 2 J j l m
  obtain ⟨D,hD,hd⟩ := SinhShellDensityCurvature.exists_bound M J j l m
  obtain ⟨E,hE,he⟩ := SinhLocalizedFrequencyMass.exists_bound hK
  refine ⟨E*(B+D),by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt hL hr hr1 ha hTr
  let A := (B+D)*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M
  have hA : 0≤A := by dsimp [A];positivity
  have hi := (SinhShellDensityFrequency.continuous_jet χ J j l m σ hs hΔ
    (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R hr a z).aestronglyMeasurable (μ:=volume)
  have hoff (y : ℝ)(hout : K*|y|≤T*r ∨ 4*K*(T*r)≤|y|) :
      ‖iteratedFDeriv ℝ J (density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖≤A/(T*r+|y|)^2 := by
    have hout' : K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y := by
      rcases hout with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simpa only [mul_assoc] using h))
    exact (hb χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hL hr hr1 ha hout').trans
      (by dsimp [A];gcongr;linarith only [hD])
  have hcurv (y : ℝ)(hy : y≠0) :
      ‖iteratedFDeriv ℝ J (density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖≤A/Real.sqrt |y| :=
    (hd χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hL hr hr1 ha hy).trans
      (by dsimp [A];gcongr;linarith only [hB])
  obtain ⟨hint,hmass⟩ := he hTr hA hi hoff hcurv
  exact ⟨hint,hmass.trans_eq (by dsimp [A];ring)⟩

end DirichletWeylBound.SinhShellDensityMass
