module

public import LeanEval.DirichletWeyl.WeylBoundDraft.MomentEndpoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianAssembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.ConductorThresholdMoment
public import LeanEval.DirichletWeyl.WeylBoundDraft.PointwiseExtraction
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaWeylEndpoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaPolynomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeFinalReduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Assembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Skeleton

set_option maxSynthPendingDepth 3

/-!
# The Weyl bound for Dirichlet L-functions of cube-free conductor

Assembly of Petrow–Young, *The Weyl bound for Dirichlet L-functions of cube-free conductor*,
Ann. of Math. 192 (2020), Corollary 1.3, from

* the pointwise extraction `weightedPointwiseExtraction` (approximate functional equation /
  subharmonicity: a pointwise value is bounded by a Gaussian-weighted local sixth moment);
* the Weyl bound for `ζ` (`zetaWeylBound`, van der Corput third-derivative test), used for `q = 1`;
* the two moment inputs, which are the content of Petrow–Young Theorems 1.1 / 1.2
  (`lowHeightAboveThreshold`, `weightedShortMomentBound`; see BLUEPRINT.md).
-/

@[expose] public section

namespace DirichletWeylBound

open Complex

/-- Pointwise extraction: a value of `L(1/2+it, χ)` is bounded by a Gaussian-weighted local sixth
moment, from the reflection bound and vertical exponential growth. -/
theorem weightedPointwiseExtraction : WeightedPointwiseExtraction :=
  PointwiseExtraction.weightedPointwiseExtraction_of_reflection_and_growth
    lFunctionReflectionBound
    (by
      intro q _ χ _ hχ
      obtain ⟨A, hA, B, hB, h⟩ := exists_vertical_exponential_growth χ hχ
      exact ⟨A, B, hA, hB, h⟩)

/-- The Weyl bound for the Riemann zeta function (case `q = 1`), from the van der Corput
polynomial bound. -/
theorem zetaWeylBound : ZetaWeylBound :=
  ZetaWeylEndpoint.zetaWeylBound_of_polynomial ZetaPolynomial.polynomialWeylBound

/-- **Prime-field character sum bound** (Deligne / Katz; [CI] §11, [PY1] §8–9):
`|Σ_{t,u ∈ 𝔽_p} χ(t) χ̄(t+1) χ̄(u) χ(u+1) ψ(ut-1)| ≤ A p` for nonprincipal `χ, ψ` mod an
odd prime `p`. Node CS of BLUEPRINT.md. -/
theorem exists_primeFieldCharacterSumBound : ∃ A : ℝ, 2 ≤ A ∧ PrimeFieldCharacterSumBound A :=
  CharSum.exists_primeFieldCharacterSumBound_of_fibreFormBound CharSum.Assembly.fibreFormBound

/-- **Positivity of central values** (Guo / Waldspurger): `L(1/2, f ⊗ χ) ≥ 0` for the even
spectral basis vectors with nonzero first coefficient. Node POS of BLUEPRINT.md. -/
theorem evenNonzeroSign : CubeFreeMomentSigns.EvenNonzeroSign :=
  POS.evenNonzeroSign'

/-- **Petrow–Young, Corollary 1.3.** The Weyl bound
`|L(1/2+it, χ)| ≪_ε q^{1/6+ε} (1+|t|)^{1/6+ε}` for primitive `χ` of cube-free conductor `q`. -/
theorem weyl_bound_cube_free (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ,
    ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ.IsPrimitive)
      (t : ℝ),
      ‖χ.LFunction (1 / 2 + I * t)‖ ≤ C * q ^ (1 / 6 + ε) * (1 + |t|) ^ (1 / 6 + ε) :=
  CubeFreeFinalReduction.corollary exists_primeFieldCharacterSumBound.choose_spec.1
    exists_primeFieldCharacterSumBound.choose_spec.2 evenNonzeroSign ε hε

end DirichletWeylBound
