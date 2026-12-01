module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHFullFamily
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHMellinDecomposition

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortHFullMellin
open Real Complex MeasureTheory ProductMellin HOctantPoisson

/-- All principal strata of the literal original retained d/dyadic/octant family. -/
def principalResidual {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)(c : ℝ) : ℂ :=
  ((2*π:ℝ)^4:ℂ)⁻¹*∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    PrincipalResidueBound.residueSum χ (AdmissibleShortHFullFamily.profile χ b T Δ M v e) c

/-- The true nonprincipal vertical Mellin integrals for the original retained family. -/
def nonprincipal {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (τ : Fin 4→ℝ) : ℂ :=
  ((2*π:ℝ)^4:ℂ)⁻¹*∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
    ∫t : Space 4,verticalSpectrum (AdmissibleShortHFullFamily.profile χ b T Δ M v e) τ t *
      SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine τ t)

def residual {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)(c : ℝ) : ℂ :=
  AdmissibleShortHFullFamily.zeroResidual χ b T Δ M+principalResidual χ b T Δ M c

/-- Exact decomposition of finiteNEW itself into explicitly defined zero/principal residual and genuine dual integrals. -/
theorem finite_eq {q : ℕ}[NeZero q](hq : q.IsCubeFree')(χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T : ℝ){Δ : ℝ}(hΔ : 0<Δ)(M : ℕ)(hQ : 0≤(q:ℝ)*T)
    {c : ℝ}(hc : 0<c)(hc1 : c<1/2)(τ : Fin 4→ℝ)(hτ : ∀i,1/2<τ i) :
    AdmissibleShortFiniteRestriction.finite χ b T Δ M=residual χ b T Δ M c+nonprincipal χ b T Δ M τ := by
  classical
  rw [AdmissibleShortHFullFamily.finite_eq χ hχ b T Δ M hQ]
  simp_rw [WeightedHBound.sum_eq_residues hq χ hχ _
    (AdmissibleShortHFullFamily.smooth χ b T hΔ M _ _) (fun _=>by norm_num)
    (AdmissibleShortHFullFamily.support χ b T Δ M _ _) hc hc1 τ hτ]
  simp only [residual,principalResidual,nonprincipal,mul_add,Finset.sum_add_distrib,
    ←Finset.mul_sum,add_assoc]

lemma integrable_nonprincipal {q : ℕ}[NeZero q](hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)(b : Bool)(T : ℝ){Δ : ℝ}(hΔ : 0<Δ)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(τ : Fin 4→ℝ)(hτ : ∀i,1/2<τ i) :
    Integrable (fun t : Space 4=>verticalSpectrum (AdmissibleShortHFullFamily.profile χ b T Δ M v e) τ t *
      SignedHDual.nonprincipal χ (AdmissibleShortHProfile.twist q b e) (verticalLine τ t)) :=
  ProductMellinShift.integrable_integrand hq χ hχ _
    (AdmissibleShortHFullFamily.smooth χ b T hΔ M v e) (fun _=>by norm_num)
    (AdmissibleShortHFullFamily.support χ b T Δ M v e) τ hτ

end DirichletWeylBound.AdmissibleShortHFullMellin
