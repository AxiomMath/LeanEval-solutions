module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NaturalShortBroadReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEOffDiagonalTails

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NaturalShortBroadNorm
open Complex NaturalShortBroadReduction
open scoped ComplexConjugate

/-- The true signed residual is kept explicitly when passing from the two actual
broad-family norms to the original broad spectral expression. -/
lemma value_le {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)
    (hΔ : 1≤Δ)(hT : Δ^2≤T)(M : ℕ)(C : ℝ)
    (hb : ∀b : Bool,‖AdmissibleShortBroadHReplacement.broad χ b T Δ M‖≤C) :
    (value χ T Δ hΔ hT M).re≤(4/Real.pi)*C-(NaturalShortReduction.residual χ T Δ hΔ hT).re := by
  have he (b : Bool) : (sign χ b T Δ M).re≤(2/Real.pi)*C := by
    apply (Complex.re_le_norm _).trans
    rw [sign,norm_mul,norm_conj]
    exact mul_le_mul (WeightedShortAFEOffDiagonalTails.norm_factor_le b) (hb b)
      (norm_nonneg _) (by positivity)
  simp only [value,Complex.sub_re,Complex.add_re]
  have hfactor : (2/Real.pi)*C+(2/Real.pi)*C=(4/Real.pi)*C := by ring
  linarith [he false,he true]

/-- A uniform norm estimate for both literal broad families, valid for every
sufficiently small width, combines with the actual NEWshort residual sign.
No selected-channel residual is replaced by an all-cusp completeness assertion. -/
theorem bound_of_norm_and_residual (M : ℕ)
    (hb : ∀η γ : ℝ,0<η → 0<γ → ∃δmax : ℝ,0<δmax ∧ δmax≤1/2 ∧
      ∀δ : ℝ,0<δ → δ≤δmax → ∃C : ℝ,0<C ∧
      ∀(q : ℕ)[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
      ∀T : ℝ,64*Real.pi*(q:ℝ)^γ≤T → ∀b : Bool,
        ‖AdmissibleShortBroadHReplacement.broad χ b T (T^δ) M‖≤C*(q:ℝ)^η*T^(1+η))
    (hr : ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive → χ≠1 →
      ∀T Δ : ℝ,∀hΔ : 1≤Δ,∀hT : Δ^2≤T,0≤(NaturalShortReduction.residual χ T Δ hΔ hT).re) :
    Bound M := by
  intro η hη γ hγ cap hcap
  obtain ⟨δmax,hmax,hhalf,hb⟩ := hb η γ hη hγ
  let δ := min cap δmax
  have hδ : 0<δ := lt_min hcap hmax
  have hδmax : δ≤δmax := min_le_right _ _
  obtain ⟨C,hC,hc⟩ := hb δ hδ hδmax
  refine ⟨δ,hδ,min_le_left _ _,hδmax.trans hhalf,(4/Real.pi)*C,by positivity,
    64*Real.pi,by nlinarith [Real.pi_gt_three],?_⟩
  intro q hq iq χ hχ hn T hT hΔ hDT
  have hh := value_le χ T (T^δ) hΔ hDT M (C*(q:ℝ)^η*T^(1+η))
    (hc q hq χ hχ T hT)
  have hs := hr q χ hχ hn T (T^δ) hΔ hDT
  nlinarith

end DirichletWeylBound.NaturalShortBroadNorm
