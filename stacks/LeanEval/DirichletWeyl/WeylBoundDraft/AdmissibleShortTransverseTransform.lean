module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactLogMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortTransverseTransform
open AdmissibleShortTransverseGeometry AdmissibleShortTransverseKernel

/-- Actual compact logarithmic density, retaining the modulus-square normalization. -/
def density {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (Ψ : Space → ℂ) (κ : ℝ → ℂ)
    (c σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (y : ℝ) (z : Space) : ℂ :=
  (Ψ z*(Real.exp (2*z 3):ℂ))*inner χ j l m κ c σ s T Δ b u r₁ r₂ a y z

lemma contDiff_density {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) {κ : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (σ u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ) :
    ContDiff ℝ ∞ (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) := by
  have he : ContDiff ℝ ∞ (fun z : Space => (Real.exp (2*z 3):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (ProductMellin.contDiff_coordinate 3)).exp)
  exact (hΨ.mul he).mul (contDiff_inner χ j l m hκ hκc hc hs hΔ hDT hb σ u r₁ r₂ y a)

lemma compact_density {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : HasCompactSupport Ψ) (κ : ℝ → ℂ)
    (c σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (y : ℝ) :
    HasCompactSupport (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) :=
  hΨ.mul_right.mul_right

/-- The genuine transverse Mellin F: compact spatial Mellin transform of the actual Gaussian
coefficient, multiplied by the true scalar exponential Mellin kernel. -/
def transform {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ) (Ψ : Space → ℂ) (κ η : ℝ → ℂ)
    (A : ℂ) (P c σ s T Δ b u r₁ r₂ : ℝ) (a : Fin 3 → ℝ) (z : Fin 4 → ℂ) (y : ℝ) : ℂ :=
  (A*ShortExponentialMultiplier.kernel η P y)*
    CompactLogMellin.transform (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) z

/-- Every actual transverse Mellin coordinate is entire; no holomorphy field is assumed. -/
theorem differentiable_update {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) {κ : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (η : ℝ → ℂ) (A : ℂ)
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (P σ u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ) (z : Fin 4 → ℂ) (i : Fin 4) :
    Differentiable ℂ (fun w => transform χ j l m Ψ κ η A P c σ s T Δ b u r₁ r₂ a
      (Function.update z i w) y) := by
  exact (CompactLogMellin.differentiable_update
    (contDiff_density χ j l m hΨ hκ hκc hc hs hΔ hDT hb σ u r₁ r₂ y a).continuous
    (compact_density χ j l m hΨc κ c σ s T Δ b u r₁ r₂ a y) z i).const_mul _

/-- Full quantitative transverse decay from explicitly displayed actual density jets. -/
theorem norm_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    {Ψ : Space → ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (hΨc : HasCompactSupport Ψ) {κ : ℝ → ℂ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (η : ℝ → ℂ) (A : ℂ)
    {c s T Δ b : ℝ} (hc : 0<c) (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T)
    (P σ u r₁ r₂ y : ℝ) (a : Fin 3 → ℝ) (z : Fin 4 → ℝ) (N : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hjet : ∀k ≤ N, (∫x : Space, ‖iteratedFDeriv ℝ k
      (CompactLogMellin.weighted (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y) z) x‖) ≤ B)
    (t : Space) :
    (1+‖t‖)^N*‖transform χ j l m Ψ κ η A P c σ s T Δ b u r₁ r₂ a (ProductMellin.verticalLine z t) y‖ ≤
      ‖A‖*‖ShortExponentialMultiplier.kernel η P y‖*((1+2*Real.pi)^N*4^N*(N+1 : ℕ)*B) := by
  have h := CompactLogMellin.vertical_bound
    (contDiff_density χ j l m hΨ hκ hκc hc hs hΔ hDT hb σ u r₁ r₂ y a)
    (compact_density χ j l m hΨc κ c σ s T Δ b u r₁ r₂ a y) z N hB hjet t
  unfold transform
  rw [norm_mul,norm_mul]
  calc
    _ = (‖A‖*‖ShortExponentialMultiplier.kernel η P y‖)*
      ((1+‖t‖)^N*‖CompactLogMellin.transform (density χ j l m Ψ κ c σ s T Δ b u r₁ r₂ a y)
        (ProductMellin.verticalLine z t)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end DirichletWeylBound.AdmissibleShortTransverseTransform
