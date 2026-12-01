module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPositiveCenterScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierLowScaled
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierHighDyadic
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCompactLinearity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierCorePointwise
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder
open CarrierCorePartition CarrierDyadicPartition

lemma support_cutoff : Function.support cutoff⊆Icc (-2:ℝ) 2 := by
  intro v hv
  apply abs_le.mp
  by_contra hn
  exact hv (cutoff_zero (le_of_not_ge hn))

/-- Actual original compact complement of the annular core, uniformly rapid in Q.
The low and high physical regions are both present, including the X comparable to T band. -/
theorem exists_bound {α β θ d D δ c : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ) (hc : 0<c) (hc1 : c≤1)
    (hd : 0<d) (hdlow : 2*CarrierSlopeBounds.upper β*d≤1) (hD : 1≤D)
    (hDhigh : 4≤CarrierSlopeBounds.lower α*D) (hδ : δ≤1/4) (M : ℝ)
    {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hs : Function.support ψ⊆Icc (-δ) δ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (Ψ : Space → ℂ),
    ∀Q T Δ σ b u r₁ r₂ x : ℝ,∀a : Fin 3 → ℝ,∀z : Space,
    1≤Q → 1≤T → 1≤Δ → Δ^2≤T → c≤Real.exp u → 0≤u+z 3 → d*(T/Real.exp u)≤1/2 →
    Q^θ≤T^2/Real.exp u → α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) →
    x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u → σ^2=1 → |b|=T → scaled a z∈S →
    ‖original χ j l m Ψ (fun v => ψ v*(1-core d D (v/(T/Real.exp u)))) σ T Δ b u r₁ r₂ x a z‖≤
      C*‖Ψ z‖*Real.exp (2*z 3)*(Real.exp (u+z 3))^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
  obtain ⟨n,hn,hgain⟩ := CarrierPositiveCenterScale.exists_order_bound hθ hc hc1 M 2
  obtain ⟨Cl,hCl,hlo⟩ := CarrierLowScaled.exists_bound hα hβ hd hdlow n hS j l m
    cutoff ψ smooth_cutoff hψ support_cutoff
  obtain ⟨Ch,hCh,hhi⟩ := CarrierHighDyadic.exists_bound hα hβ n hn hS j l m hδ ψ hψ hs
  let C := Cl*(c⁻¹+1/d)^n+Ch*(c⁻¹+1)^n
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro q χ Ψ Q T Δ σ b u r₁ r₂ x a z hQ hT hΔ hDT hu huz hRsmall hU hξlo hξhi hσ hbt ha
  have hR : 0<T/Real.exp u := by positivity
  have hscale : Real.exp u*(T/Real.exp u)=T := by field_simp
  have hX : c≤Real.exp u := hu
  have hXp : 1≤Real.exp (u+z 3) := Real.one_le_exp_iff.mpr huz
  have hl := hlo χ (T/Real.exp u) (Real.exp u) (Real.exp (u+z 3))
    (x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)) σ T Δ b (Real.exp r₁) (Real.exp r₂) (scaled a z)
    hR hRsmall hscale (Real.exp_pos u) hXp hT hΔ hDT hξlo hξhi hσ hbt ha
  have hh := hhi χ D (T/Real.exp u) (Real.exp u) (Real.exp (u+z 3))
    (x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)) σ T Δ b (Real.exp r₁) (Real.exp r₂) (scaled a z)
    hD hDhigh hR hscale (Real.exp_pos u) hXp hT hΔ hDT hξlo hξhi hσ hbt ha
  have hgl := hgain Q T Δ (Real.exp u) (1/d) hQ hT (by linarith) hX (by positivity) hDT hU
  have hgh := hgain Q T Δ (Real.exp u) 1 hQ hT (by linarith) hX (by norm_num) hDT hU
  simp only [one_mul] at hgh
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hloeq : (fun v => ψ v*low d (v/(T/Real.exp u)))=
      (fun v => cutoff (v/(d*(T/Real.exp u)))*ψ v) := by
    funext v
    unfold low
    rw [div_div,mul_comm (T/Real.exp u) d,mul_comm]
  have hhieq : (fun v => ψ v*high D (v/(T/Real.exp u)))=
      (fun v => ψ v*(1-cutoff (v/(D*(T/Real.exp u))))) := by
    funext v
    unfold high
    rw [div_div,mul_comm (T/Real.exp u) D]
  rw [CarrierCompactLinearity.compact_split χ j l m Ψ hψ hψc d D (T/Real.exp u) σ hΔ
    (by nlinarith : Δ≤T) hbt.le u r₁ r₂ x a]
  apply (norm_add_le _ _).trans
  rw [CarrierCompactLinearity.norm_original,CarrierCompactLinearity.norm_original]
  simp_rw [congrFun hloeq,congrFun hhieq]
  have hlo' := mul_le_mul_of_nonneg_left hl (show 0≤‖Ψ z‖*Real.exp (2*z 3) by positivity)
  have hhi' := mul_le_mul_of_nonneg_left hh (show 0≤‖Ψ z‖*Real.exp (2*z 3) by positivity)
  apply (add_le_add hlo' hhi').trans
  calc
    _ ≤ (‖Ψ z‖*Real.exp (2*z 3))*(Cl*(Real.exp (u+z 3))^(-3/2:ℝ)*(T/Real.exp u)*((c⁻¹+1/d)^n*Q^(-M)))+
      (‖Ψ z‖*Real.exp (2*z 3))*(Ch*(Real.exp (u+z 3))^(-3/2:ℝ)*(T/Real.exp u)*((c⁻¹+1)^n*Q^(-M))) := by gcongr
    _ = _ := by dsimp [C];ring

end DirichletWeylBound.CarrierCorePointwise
