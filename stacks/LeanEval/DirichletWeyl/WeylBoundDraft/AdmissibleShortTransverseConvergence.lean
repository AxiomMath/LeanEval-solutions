module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactUnitaryIntegral

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseConvergence
open AdmissibleShortTransverseGeometry AdmissibleShortTransverseKernel AdmissibleShortTransverseTransform

lemma continuous_density_joint {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) {κ : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) :
    Continuous (fun p : Space×ℝ => density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a p.2 p.1) := by
  have he : Continuous (fun p : Space×ℝ => (Real.exp (2*p.1 3):ℂ)) :=
    Complex.ofRealCLM.continuous.comp (Real.continuous_exp.comp
      (continuous_const.mul ((ProductMellin.contDiff_coordinate 3).continuous.comp continuous_fst)))
  exact ((hΨ.continuous.comp continuous_fst).mul he).mul
    (contDiff_inner_joint χ j l m hκ hκc hc hs hΔ hDT hb σ u r₁ r₂ a).continuous

/-- Genuine all-y absolute domination from actual compact amplitudes, before any sharp estimate.
The convergence constant may depend on all fixed analytic parameters. -/
theorem exists_weighted_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) {κ : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (c σ u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (zeta : Fin 4 → ℂ) :
    ∃B : ℝ,0 ≤ B ∧ ∀z y,
      ‖Complex.exp (-∑i,zeta i*(z i:ℂ))*density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y z‖ ≤
        (tsupport Ψ).indicator (fun _ => B) z := by
  let F : Space×ℝ → ℂ := fun p =>
    (Complex.exp (-∑i,zeta i*(p.1 i:ℂ))*(Ψ p.1*(Real.exp (2*p.1 3):ℂ)))*
      (κ p.2*AdmissibleShortFullLogGaussianPhysical.physical χ j l m σ s T Δ b (coordinates u r₁ r₂ a p))
  have hexp : Continuous (fun p : Space×ℝ => Complex.exp (-∑i,zeta i*(p.1 i:ℂ))) :=
    (Complex.continuous_exp.comp (MellinHolomorphy.continuous_direction zeta)).comp continuous_fst
  have hexp2 : Continuous (fun p : Space×ℝ => (Real.exp (2*p.1 3):ℂ)) :=
    Complex.ofRealCLM.continuous.comp (Real.continuous_exp.comp
      (continuous_const.mul ((ProductMellin.contDiff_coordinate 3).continuous.comp continuous_fst)))
  have hF : Continuous F := (hexp.mul ((hΨ.continuous.comp continuous_fst).mul hexp2)).mul
    ((hκ.continuous.comp continuous_snd).mul
      ((AdmissibleShortFullLogGaussianPhysical.contDiff_physical χ j l m σ hs hΔ hDT hb).continuous.comp
        (contDiff_coordinates u r₁ r₂ a).continuous))
  have hz : ∀z v,(z,v)∉tsupport Ψ×ˢ tsupport κ → F (z,v)=0 := by
    intro z v hv
    by_cases hz : z∈tsupport Ψ
    · have hk : v∉tsupport κ := fun h => hv ⟨hz,h⟩
      simp only [F,image_eq_zero_of_notMem_tsupport hk,zero_mul,mul_zero]
    · simp only [F,image_eq_zero_of_notMem_tsupport hz,zero_mul,mul_zero]
  obtain ⟨B,hB,hbound⟩ := CompactUnitaryIntegral.exists_bound hF hΨc hκc hz
  refine ⟨B,hB,?_⟩
  intro z y
  have he : (∫v : ℝ,CoshMellinSmoothCutoff.phase c b y v*F (z,v))=
      Complex.exp (-∑i,zeta i*(z i:ℂ))*density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y z := by
    unfold density AdmissibleShortTransverseKernel.inner
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with v
    dsimp only [F]
    ring
  rw [← he]
  exact hbound (CoshMellinSmoothCutoff.phase c b y) (fun v => (CoshMellinSmoothCutoff.norm_phase c b y v).le) z

/-- Absolute joint convergence of the actual compact transverse/scalar-Mellin reconstruction. -/
theorem integrable_joint {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) {κ η : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hη : ContDiff ℝ ∞ η) {a₀ a₁ : ℝ} (ha₀ : 0<a₀) (heta : Function.support η ⊆ Icc a₀ a₁)
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (P σ u r₁ r₂ x : ℝ) (a : Fin 3 → ℝ) (zeta : Fin 4 → ℂ) :
    Integrable (fun p : Space×ℝ => ShortExponentialMultiplier.kernel η P p.2*
      (Complex.exp (-∑i,zeta i*(p.1 i:ℂ))*ShortMellinSeparation.character
        (x*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)) p.2*
        density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a p.2 p.1)) := by
  obtain ⟨B,hB,hbound⟩ := exists_weighted_bound χ j l m hΨ hΨc hκ hκc hs hΔ hDT hb c σ u r₁ r₂ a zeta
  have hexp := ((Complex.continuous_exp.comp (MellinHolomorphy.continuous_direction zeta)).comp
    (continuous_fst : Continuous (fun p : Space×ℝ => p.1))).measurable
  have hr : Measurable (fun p : Space×ℝ => x*CubicPhaseMellin.ratio (ProductMellin.expPoint p.1)) := by
    simp_rw [CubicPhaseMellin.ratio_expPoint]
    have hcoords (i : Fin 4) := (ProductMellin.contDiff_coordinate i).continuous.measurable
    unfold CubicPhaseMellin.linearRatio
    fun_prop
  have hchar := ShortMellinSeparation.measurable_character.comp (hr.prodMk measurable_snd)
  apply CompactUnitaryIntegral.integrable_kernel_product
    ((hexp.mul hchar).mul (continuous_density_joint χ j l m hΨ hκ hκc hc hs hΔ hDT hb σ u r₁ r₂ a).measurable)
    hΨc hB _ (ShortExponentialMultiplier.integrable_kernel hη ha₀ heta P)
  intro z y
  change ‖Complex.exp (-∑i,zeta i*(z i:ℂ))*ShortMellinSeparation.character
    (x*CubicPhaseMellin.ratio (ProductMellin.expPoint z)) y*
    density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y z‖ ≤ _
  rw [mul_right_comm, norm_mul,ShortMellinSeparation.norm_character,mul_one]
  exact hbound z y

end DirichletWeylBound.AdmissibleShortTransverseConvergence
