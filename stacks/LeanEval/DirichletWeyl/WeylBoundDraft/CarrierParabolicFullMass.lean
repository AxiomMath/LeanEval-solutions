module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicExteriorMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierParabolicCentralMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierVerticalMassAdd

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CarrierParabolicFullMass
open Complex Real Set MeasureTheory
open scoped ContDiff
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- Genuine full original compact-v Mellin mass, including zero, central and all exterior shells. -/
theorem exists_bound {P : Type*}(F : UniformLogProfileFamily P)(ρ : Fin 4→ℝ)
    {A : Set (Fin 3→ℝ)}(hA : IsCompact A){ψ : ℝ→ℂ}(hψ : ContDiff ℝ ∞ ψ)
    {δ : ℝ}(hδ : δ≤1/4)(hψs : Function.support ψ⊆Icc (-δ) δ)
    {α β γ D : ℝ}(hα : 0<α)(hβ : 0<β)(hγ : 0≤γ)(hD : 1≤D)(hDhigh : 4≤CarrierSlopeBounds.lower α*D)
    (j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀p : P,∀ {q : ℕ}(χ : DirichletCharacter ℂ q),
    ∀σ T Δ b u r₁ r₂ x : ℝ,∀a : Fin 3→ℝ,
    0<T → σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → |x|≤γ*Real.exp u →
    (∀z∈tsupport (F.value p),0≤u+z 3∧scaled a z∈A) →
    (∀z∈F.supportSet,α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) ∧
      x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u) →
    Integrable (fun t : Space=>(1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform
      (original χ j l m (F.value p) ψ σ T Δ b u r₁ r₂ x a) (ProductMellin.verticalLine ρ t)‖) ∧
    (∫t : Space,(1+‖ProductMellin.verticalLine ρ t‖)^4*‖CompactLogMellin.transform
      (original χ j l m (F.value p) ψ σ T Δ b u r₁ r₂ x a) (ProductMellin.verticalLine ρ t)‖)≤
      C*Δ^20*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^10 := by
  have hψc : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψs
  have hψs' : Function.support ψ⊆Icc (-1:ℝ) 1 := by
    intro v hv
    have hh := hψs hv
    constructor <;> linarith [hh.1,hh.2]
  have hDp : 0<D := by linarith
  obtain ⟨C,hC,hc⟩ := CarrierParabolicCentralMass.exists_bound F ρ hA j l m hψ hψs' hγ hDp
  obtain ⟨J,hJ,hj⟩ := CarrierParabolicExteriorMass.exists_bound F ρ hA hψ hδ hψs hα hβ hγ hD hDhigh j l m
  refine ⟨C+2*J,by positivity,?_⟩
  intro p q χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar hξ
  let R := D*CarrierParabolicScale.radius T (Real.exp u)
  let κ₁ := CarrierParabolicCutoff.central ψ R
  let κ₂ := CarrierParabolicCutoff.exterior ψ R
  have hk₁ : ContDiff ℝ ∞ κ₁ := CarrierParabolicCutoff.smooth hψ R
  have hk₂ : ContDiff ℝ ∞ κ₂ := hψ.mul (contDiff_const.sub (CarrierDyadicPartition.smooth_cutoff.comp (by fun_prop)))
  have hc₁ : HasCompactSupport κ₁ := CarrierParabolicCutoff.compact hψc R
  have hc₂ : HasCompactSupport κ₂ := hψc.mul_right
  have hDT' : Δ≤T := by nlinarith
  let f := original χ j l m (F.value p) κ₁ σ T Δ b u r₁ r₂ x a
  let g := original χ j l m (F.value p) κ₂ σ T Δ b u r₁ r₂ x a
  have hf := CarrierTransverseRawJets.contDiff_original χ j l m (F.smooth p) hk₁ hc₁ hΔ hDT' hbt.le σ u r₁ r₂ x a
  have hg := CarrierTransverseRawJets.contDiff_original χ j l m (F.smooth p) hk₂ hc₂ hΔ hDT' hbt.le σ u r₁ r₂ x a
  have hfc := CarrierTransverseRawJets.compact_original χ j l m (F.compact_value p) κ₁ σ T Δ b u r₁ r₂ x a
  have hgc := CarrierTransverseRawJets.compact_original χ j l m (F.compact_value p) κ₂ σ T Δ b u r₁ r₂ x a
  have he : original χ j l m (F.value p) ψ σ T Δ b u r₁ r₂ x a=fun z=>f z+g z := by
    calc
      _ = original χ j l m (F.value p) (fun v=>κ₁ v+κ₂ v) σ T Δ b u r₁ r₂ x a :=
        congrArg (fun κ=>original χ j l m (F.value p) κ σ T Δ b u r₁ r₂ x a) (CarrierParabolicCutoff.split ψ R)
      _ = _ := CarrierCompactLinearity.original_add χ j l m (F.value p) hk₁ hk₂ hc₁ hc₂ σ hΔ hDT' hbt.le u r₁ r₂ x a
  obtain ⟨hi₁,hm₁⟩ := hc p χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar
  obtain ⟨hi₂,hm₂⟩ := hj p χ σ T Δ b u r₁ r₂ x a hT hσ hΔ hDT hbt hx hpar hξ
  obtain ⟨hi,hm⟩ := CarrierVerticalMassAdd.mass_add hf hg hfc hgc ρ hi₁ hi₂
  rw [he]
  refine ⟨hi,hm.trans ((add_le_add hm₁ hm₂).trans ?_)⟩
  have hlen := CarrierParabolicScale.length hT (Real.exp_pos u)
  have hd20 : 1≤Δ^20 := one_le_pow₀ hΔ
  have hV : 1≤1+T^2/Real.exp u := by linarith [div_nonneg (sq_nonneg T) (Real.exp_pos u).le]
  have hVpow : 1+T^2/Real.exp u≤(1+T^2/Real.exp u)^10 := by
    simpa only [pow_one] using pow_le_pow_right₀ hV (by norm_num : 1≤(10:ℕ))
  calc
    _ ≤ C*Δ^20*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^10+
        J*Δ^20*(Real.exp u)^(-3/2:ℝ)*(2*(1+T^2/Real.exp u)/T) := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left hlen (by positivity))
      calc
        _ = C*1*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^10 := by ring
        _ ≤ _ := by gcongr
    _ = C*Δ^20*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^10+
        (2*J*Δ^20*(Real.exp u)^(-3/2:ℝ)/T)*(1+T^2/Real.exp u) := by ring
    _ ≤ C*Δ^20*(Real.exp u)^(-3/2:ℝ)/T*(1+T^2/Real.exp u)^10+
        (2*J*Δ^20*(Real.exp u)^(-3/2:ℝ)/T)*(1+T^2/Real.exp u)^10 := by gcongr
    _ = _ := by ring

end DirichletWeylBound.CarrierParabolicFullMass
