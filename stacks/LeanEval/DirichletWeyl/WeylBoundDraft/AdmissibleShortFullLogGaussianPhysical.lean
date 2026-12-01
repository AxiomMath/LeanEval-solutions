module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullLogGaussianParameters
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortGaussianPhysical

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortFullLogGaussianPhysical
open AdmissibleShortFullLogGaussianParameters
abbrev Space := EuclideanSpace ℝ (Fin 7)

/-- Physical coordinates are (logX,v,a0,a1,a2,logY1,logY2). -/
def stationary (x : Space) : Fin 3 → ℝ := ![x 2,x 3,x 4]

def path (Δ : ℝ) (x : Space) : ℝ × AdmissibleShortFullLogGaussianAmplitude.Param :=
  (x 0+Real.log (Real.cosh (x 1)),parameters (x 1) (stationary x) (Δ*x 1) (x 5) (x 6))

lemma contDiff_path (Δ : ℝ) : ContDiff ℝ ∞ (path Δ) := by
  apply ContDiff.prodMk
  · exact (contDiff_piLp_apply 2).add
      ((Real.contDiff_cosh.comp (contDiff_piLp_apply 2)).log (fun x => (Real.cosh_pos (x 1)).ne'))
  · apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i <;> dsimp [parameters,stationary] <;> fun_prop

/-- Actual jointly smooth physical Gaussian packet with every logarithmic scale free. -/
def physical {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b : ℝ) (x : Space) : ℂ :=
  AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b (path Δ x).1 (path Δ x).2

lemma contDiff_physical {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ : ℝ) {s T Δ b : ℝ} (hs : s^2=1) (hΔ : 1 ≤ Δ) (hDT : Δ ≤ T) (hb : |b| ≤ T) :
    ContDiff ℝ ∞ (physical χ j l m σ s T Δ b) :=
  (AdmissibleShortFullLogGaussianBound.contDiff_packet χ j l m σ hs hΔ hDT hb).comp (contDiff_path Δ)

/-- Exact physical coordinates of the original fixed-scale packet. -/
def point (X v : ℝ) (a : Fin 3 → ℝ) (Y₁ Y₂ : ℝ) : Space :=
  WithLp.toLp 2 ![Real.log X,v,a 0,a 1,a 2,Real.log Y₁,Real.log Y₂]

lemma physical_point {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ v : ℝ) {X : ℝ} (hX : 0<X) (a : Fin 3 → ℝ) :
    physical χ j l m σ s T Δ b (point X v a Y₁ Y₂)=
      AdmissibleShortGaussianPhysical.physical χ j l m σ s T Δ b Y₁ Y₂ X a v := by
  have ha : stationary (point X v a Y₁ Y₂)=a := by
    funext i
    fin_cases i <;> rfl
  unfold physical path
  change AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b
    (Real.log X+Real.log (Real.cosh v))
    (parameters v (stationary (point X v a Y₁ Y₂)) (Δ*v) (Real.log Y₁) (Real.log Y₂))=_
  rw [ha,← Real.log_mul hX.ne' (Real.cosh_pos v).ne',packet_eq]
  rfl

end DirichletWeylBound.AdmissibleShortFullLogGaussianPhysical
