module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHDecomposition
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedHBound

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHMellinDecomposition
open Complex Real MeasureTheory ProductMellin HOctantPoisson

/-- All sixteen principal strata of each of the eight actual NEWshort profiles. -/
def principalResidual {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(R M : ℕ)(c : ℝ) : ℂ :=
  ((2*π:ℝ)^4:ℂ)⁻¹ * ∑e : Signs,PrincipalResidueBound.residueSum χ
    (AdmissibleShortHFinite.profile χ b T Δ d n e ![M,M,M,R]) c

/-- The true nonprincipal Mellin integrals on the chosen four-dimensional vertical line. -/
def nonprincipal {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(R M : ℕ)(τ : Fin 4→ℝ) : ℂ :=
  ((2*π:ℝ)^4:ℂ)⁻¹ * ∑e : Signs,∫t : Space 4,
    verticalSpectrum (AdmissibleShortHFinite.profile χ b T Δ d n e ![M,M,M,R]) τ t *
      SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine τ t)

/-- Explicit residual: zero frequencies plus all principal Mellin strata. -/
def residual {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ d : ℝ)
    (n : DyadicSeries.Scale)(R M : ℕ)(c : ℝ) : ℂ :=
  AdmissibleShortHDecomposition.zeroResidual χ b T Δ d n R M+
    principalResidual χ b T Δ d n R M c

/-- Unconditional exact arithmetic/Mellin decomposition of the literal finite NEWshort Poisson sum. -/
theorem finite_eq {q : ℕ}[NeZero q](hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)(b : Bool)(T : ℝ)
    {Δ d : ℝ}(hΔ : 0<Δ)(hd : 0<d)(n : DyadicSeries.Scale)(R M : ℕ)
    {c : ℝ}(hc : 0<c)(hc1 : c<1/2)(τ : Fin 4→ℝ)(hτ : ∀i,1/2<τ i) :
    AdmissibleShortHDecomposition.finite χ b T Δ d n R M=
      residual χ b T Δ d n R M c+nonprincipal χ b T Δ d n R M τ := by
  classical
  rw [AdmissibleShortHDecomposition.finite_eq χ hχ]
  simp_rw [WeightedHBound.sum_eq_residues hq χ hχ _
    (AdmissibleShortHFinite.smooth χ b T hΔ hd n _ _) (fun _=>by norm_num)
    (AdmissibleShortHFinite.support χ b T Δ d n _ _) hc hc1 τ hτ]
  simp only [principalResidual,nonprincipal,residual,mul_add,Finset.sum_add_distrib,
    ←Finset.mul_sum,add_assoc]

lemma integrable_nonprincipal {q : ℕ}[NeZero q](hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)(b : Bool)(T : ℝ)
    {Δ d : ℝ}(hΔ : 0<Δ)(hd : 0<d)(n : DyadicSeries.Scale)(R M : ℕ)
    (e : Signs)(τ : Fin 4→ℝ)(hτ : ∀i,1/2<τ i) :
    Integrable (fun t : Space 4=>
      verticalSpectrum (AdmissibleShortHFinite.profile χ b T Δ d n e ![M,M,M,R]) τ t *
        SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine τ t)) :=
  ProductMellinShift.integrable_integrand hq χ hχ _
    (AdmissibleShortHFinite.smooth χ b T hΔ hd n e _) (fun _=>by norm_num)
    (AdmissibleShortHFinite.support χ b T Δ d n e _) τ hτ

end DirichletWeylBound.AdmissibleShortHMellinDecomposition
