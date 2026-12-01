module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierTransverseRemainder
public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierLargeQPhysicalScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseJointJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.CarrierTransversePointwise
open AdmissibleShortTransverseGeometry GaussianTransverseChart CarrierTransverseRemainder

/-- The exact physical spatial scale in the normalized transverse coordinates. -/
lemma physical_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z : Space) (v : ℝ) :
    AdmissibleShortFullLogGaussianPhysical.physical χ j l m σ s T Δ b (coordinates u r₁ r₂ a (z,v))=
      AdmissibleShortGaussianPhysical.physical χ j l m σ s T Δ b (Real.exp r₁) (Real.exp r₂)
        (Real.exp (u+z 3)) (scaled a z) v := by
  have he : coordinates u r₁ r₂ a (z,v)=
      AdmissibleShortFullLogGaussianPhysical.point (Real.exp (u+z 3)) v (scaled a z) (Real.exp r₁) (Real.exp r₂) := by
    ext i
    fin_cases i <;> simp [coordinates,AdmissibleShortFullLogGaussianPhysical.point,scaled]
  rw [he,AdmissibleShortFullLogGaussianPhysical.physical_point]
  exact Real.exp_pos _

/-- The literal raw coefficient with a fixed physical v-cutoff has arbitrary Q-saving at every
transverse point. The true Jacobian, physical spatial scale and outer weight remain explicit. -/
theorem exists_bound {α β θ : ℝ} (hα : 0<α) (hβ : 0<β) (hθ : 0<θ)
    (M : ℝ) {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) (j l m : ℕ)
    (κ : ℝ → ℂ) (hκ : ContDiff ℝ ∞ κ) (hs : Function.support κ ⊆ Icc (-2:ℝ) 2)
    (hoff : ∀ w∈tsupport κ, |w|≤1/CarrierSlopeBounds.upper β ∨ 4/CarrierSlopeBounds.lower α≤|w|) :
    ∃ C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (Ψ : Space → ℂ),
    ∀ Q T Δ σ b u r₁ r₂ x : ℝ, ∀ a : Fin 3 → ℝ, ∀z : Space,
    1≤Q → 1≤T → 1≤Δ → Δ^2≤T → 0≤u → 0≤u+z 3 → 2*T≤Real.exp u →
    Q^θ≤T^2/Real.exp u → α*Real.exp u≤x*CubicPhaseMellin.ratio (ProductMellin.expPoint z) →
    x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)≤β*Real.exp u →
    σ^2=1 → |b|=T → scaled a z∈S →
    ‖original χ j l m Ψ (fun v => κ (v/(T/Real.exp u))) σ T Δ b u r₁ r₂ x a z‖≤
      C*‖Ψ z‖*Real.exp (2*z 3)*(Real.exp (u+z 3))^(-3/2:ℝ)*(T/Real.exp u)*Q^(-M) := by
  obtain ⟨C,hC,hb⟩ := CarrierLargeQPhysicalScale.exists_bound hα hβ hθ M hS j l m κ hκ hs hoff
  refine ⟨C,hC,?_⟩
  intro q χ Ψ Q T Δ σ b u r₁ r₂ x a z hQ hT hΔ hDT hu huz hXT hU hξlo hξhi hσ hbt ha
  have h := hb χ Q T Δ (Real.exp u) (Real.exp (u+z 3))
    (x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)) σ b (Real.exp r₁) (Real.exp r₂)
    (scaled a z) hQ hT hΔ hDT (Real.one_le_exp_iff.mpr hu) (Real.one_le_exp_iff.mpr huz) hXT hU hξlo hξhi hσ hbt ha
  rw [original_eq,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have he : (fun v => integrand χ j l m (fun v => κ (v/(T/Real.exp u))) σ T Δ b u r₁ r₂ x a z v)=
      (fun v => κ (v/(T/Real.exp u))*CoshResidualPhase.factor (σ*(x*CubicPhaseMellin.ratio (ProductMellin.expPoint z))) v*
        (ShortPacketIdentity.centerPhase (-1) b v*AdmissibleShortGaussianPhysical.physical χ j l m σ (-1) T Δ b
          (Real.exp r₁) (Real.exp r₂) (Real.exp (u+z 3)) (scaled a z) v)) := by
    funext v
    unfold integrand
    rw [physical_eq]
  rw [he]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤‖Ψ z‖*Real.exp (2*z 3))).trans_eq (by ring)

end DirichletWeylBound.CarrierTransversePointwise
