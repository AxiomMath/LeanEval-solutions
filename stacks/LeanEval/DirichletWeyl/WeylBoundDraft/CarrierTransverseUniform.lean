module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransversePointwise
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLocalizedJointJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierTransverseUniform
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- The actual compact transverse weight and Jacobian are absorbed into a genuine uniform
constant. The spatial normalization is the original exp(u)^(-3/2), not a point-dependent scale. -/
theorem exists_bound {α β θ : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ)
    (M : ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (κ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    (hoff : ∀ w∈tsupport κ, |w|≤1/CarrierSlopeBounds.upper β ∨ 4/CarrierSlopeBounds.lower α≤|w|)
    {Ψ : Space → ℂ} (hΨ : Continuous Ψ) (hΨc : HasCompactSupport Ψ) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀ Q T Δ σ b u r₁ r₂ x : ℝ, ∀ a : Fin 3 → ℝ,
    1≤Q → 1≤T → 1≤Δ → Δ^2≤T → 0≤u → 2*T≤Real.exp u → Q^θ≤T^2/Real.exp u →
    σ^2=1 → |b|=T →
    (∀z∈tsupport Ψ, 0≤u+z 3 ∧ α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u ∧ scaled a z∈S) → ∀z : Space,
    ‖original χ j l m Ψ (fun v => κ (v/(T/Real.exp u))) σ T Δ b u r₁ r₂ x a z‖≤
      C*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
  obtain ⟨C,hC,hb⟩ := CarrierTransversePointwise.exists_bound hα hβ hθ M hS j l m κ hκ hs hoff
  have hec : Continuous (fun z : Space => Ψ z*(Real.exp (z 3/2):ℂ)) := by
    exact hΨ.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp ((ProductMellin.contDiff_coordinate 3).continuous.div_const 2)))
  obtain ⟨D,hD⟩ := hΨc.exists_bound_of_continuousOn hec.continuousOn
  let E : ℝ := max D 1
  have hE : 0<E := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C*E,by positivity,?_⟩
  intro q χ Q T Δ σ b u r₁ r₂ x a hQ hT hΔ hDT hu hXT hU hσ hbt hpar z
  by_cases hz : z∈tsupport Ψ
  · obtain ⟨huz,hξlo,hξhi,ha⟩ := hpar z hz
    have h := hb χ Ψ Q T Δ σ b u r₁ r₂ x a z hQ hT hΔ hDT hu huz hXT hU hξlo hξhi hσ hbt ha
    have hd : ‖Ψ z‖*Real.exp (z 3/2)≤E := by
      have hh := hD z hz
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le] at hh
      exact hh.trans (le_max_left _ _)
    have he : Real.exp (2*z 3)*(Real.exp (u+z 3))^(-3/2:ℝ)=
        (Real.exp u)^(-3/2:ℝ)*Real.exp (z 3/2) := by
      rw [AdmissibleShortLocalizedJointJets.exp_rpow_add]
      calc
        _ = (Real.exp u)^(-3/2:ℝ)*(Real.exp (2*z 3)*Real.exp ((-3/2:ℝ)*z 3)) := by ring
        _ = _ := by rw [←Real.exp_add];congr 1;congr 1;ring
    apply h.trans
    calc
      _ = C*(‖Ψ z‖*Real.exp (z 3/2))*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
        calc
          _ = C*‖Ψ z‖*(Real.exp (2*z 3)*(Real.exp (u+z 3))^(-3/2:ℝ))*(T/Real.exp u)*Q^(-M) := by ring
          _ = _ := by rw [he];ring
      _ ≤ _ := by gcongr
  · have hz0 : Ψ z=0 := image_eq_zero_of_notMem_tsupport hz
    rw [original_eq,hz0,zero_mul,zero_mul,norm_zero]
    positivity

end DirichletWeylBound.CarrierTransverseUniform
