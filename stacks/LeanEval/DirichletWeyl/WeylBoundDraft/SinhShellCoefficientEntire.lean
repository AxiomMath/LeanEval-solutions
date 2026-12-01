module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellCoefficientMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellCoefficientEntire
open ProductMellin

/-- The actual original broad MINUS logarithmic density is compact and smooth in H. -/
lemma density_smooth {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ}
    (hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(Y₁ Y₂ u R : ℝ)
    {r : ℝ}(hr : 0<r)(a : Fin 3→ℝ)(y : ℝ) :
    ContDiff ℝ ∞ (fun z : Space 4=>F.value p z*(Real.exp (2*z 3):ℂ)*
      SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a z) := by
  have he : ContDiff ℝ ∞ (fun z : Space 4=>(Real.exp (2*z 3):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul (contDiff_coordinate 3)).exp)
  exact ((F.smooth p).mul he).mul ((SinhShellDensityFrequency.smooth χ j l m σ hs hΔ hDT hb
    Y₁ Y₂ u R hr a).comp (contDiff_id.prodMk contDiff_const))

/-- Every true scalar coefficient is entire in every complex Mellin coordinate;
the scalar phase multiplier is independent of that coordinate. -/
lemma differentiable_update {P : Type*}(F : UniformLogProfileFamily P)(p : P)(η : ℝ→ℂ)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ}
    (hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(Y₁ Y₂ u R U : ℝ)
    {r : ℝ}(hr : 0<r)(a : Fin 3→ℝ)(z : Fin 4→ℂ)(y : ℝ)(i : Fin 4) :
    Differentiable ℂ (fun w=>SinhShellCoefficientMass.coefficient F p η χ j l m σ s T Δ b
      Y₁ Y₂ u r R U a (Function.update z i w) y) := by
  exact (CompactLogMellin.differentiable_update
    (density_smooth F p χ j l m σ hs hΔ hDT hb Y₁ Y₂ u R hr a y).continuous
    (F.compact_value p).mul_right.mul_right z i).const_mul _

end DirichletWeylBound.SinhShellCoefficientEntire
