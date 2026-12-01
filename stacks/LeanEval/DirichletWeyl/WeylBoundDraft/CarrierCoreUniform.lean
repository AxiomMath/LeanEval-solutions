module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierCorePointwise
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformLogProfileFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortLocalizedJointJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierCoreUniform
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- The actual compact transverse weight and Jacobian are absorbed into a genuine uniform
constant. The spatial normalization is the original exp(u)^(-3/2), not a point-dependent scale. -/
theorem exists_bound {P : Type*} (F : UniformLogProfileFamily P)
    {α β θ d D δ : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ)
    (hd : 0<d) (hdlow : 2*CarrierSlopeBounds.upper β*d≤1) (hD : 1≤D)
    (hDhigh : 4≤CarrierSlopeBounds.lower α*D) (hδ : δ≤1/4) (M : ℝ)
    {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hs : Function.support ψ⊆Icc (-δ) δ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
    ∀Q T Δ σ b u r₁ r₂ x : ℝ,∀a : Fin 3 → ℝ,
    1≤Q → 1≤T → 1≤Δ → Δ^2≤T → d*(T/Real.exp u)≤1/2 → Q^θ≤T^2/Real.exp u → σ^2=1 → |b|=T →
    (∀z∈tsupport (F.value p),0≤u+z 3 ∧ α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u ∧ scaled a z∈S) → ∀z : Space,
    ‖original χ j l m (F.value p) (fun v => ψ v*(1-CarrierCorePartition.core d D (v/(T/Real.exp u)))) σ T Δ b u r₁ r₂ x a z‖≤
      C*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
  obtain ⟨Z,hZ⟩ := F.compact.exists_bound_of_continuousOn (ProductMellin.contDiff_coordinate 3).continuous.continuousOn
  let L : ℝ := max Z 0
  have hL : 0≤L := le_max_right _ _
  let c : ℝ := Real.exp (-L)
  have hc : 0<c := Real.exp_pos _
  have hc1 : c≤1 := Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨C,hC,hb⟩ := CarrierCorePointwise.exists_bound hα hβ hθ hc hc1 hd hdlow hD hDhigh hδ M hS j l m ψ hψ hs
  obtain ⟨A,hA,hvalue⟩ := F.jets 0
  let E : ℝ := A*Real.exp (L/2)
  have hE : 0<E := by dsimp [E];positivity
  refine ⟨C*E,by positivity,?_⟩
  intro p q χ Q T Δ σ b u r₁ r₂ x a hQ hT hΔ hDT hRsmall hU hσ hbt hpar z
  by_cases hz : z∈tsupport (F.value p)
  · obtain ⟨huz,hξlo,hξhi,ha⟩ := hpar z hz
    have hzL : z 3≤L := by
      have hh := hZ z (F.support p hz)
      rw [Real.norm_eq_abs] at hh
      exact (le_abs_self _).trans (hh.trans (le_max_left _ _))
    have hcenter : c≤Real.exp u := Real.exp_le_exp.mpr (by linarith)
    have h := hb χ (F.value p) Q T Δ σ b u r₁ r₂ x a z hQ hT hΔ hDT hcenter huz hRsmall hU hξlo hξhi hσ hbt ha
    have hd : ‖F.value p z‖*Real.exp (z 3/2)≤E := by
      have hh := hvalue p 0 (le_refl 0) z (F.support p hz)
      rw [norm_iteratedFDeriv_zero] at hh
      exact mul_le_mul hh (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by linarith)
    have he : Real.exp (2*z 3)*(Real.exp (u+z 3))^(-3/2:ℝ)=
        (Real.exp u)^(-3/2:ℝ)*Real.exp (z 3/2) := by
      rw [AdmissibleShortLocalizedJointJets.exp_rpow_add]
      calc
        _ = (Real.exp u)^(-3/2:ℝ)*(Real.exp (2*z 3)*Real.exp ((-3/2:ℝ)*z 3)) := by ring
        _ = _ := by rw [←Real.exp_add];congr 1;congr 1;ring
    apply h.trans
    calc
      _ = C*(‖F.value p z‖*Real.exp (z 3/2))*(Real.exp u)^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
        calc
          _ = C*‖F.value p z‖*(Real.exp (2*z 3)*(Real.exp (u+z 3))^(-3/2:ℝ))*(T/Real.exp u)*Q^(-M) := by ring
          _ = _ := by rw [he];ring
      _ ≤ _ := by gcongr
  · have hz0 : F.value p z=0 := image_eq_zero_of_notMem_tsupport hz
    rw [original_eq,hz0,zero_mul,zero_mul,norm_zero]
    positivity

end DirichletWeylBound.CarrierCoreUniform
