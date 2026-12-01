module

public import LeanEval.DirichletWeyl.WeylBoundDraft.KLCompactLinear
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.KLHilbertIsometry
open MeasureTheory PositiveWeightedL2Core KLHilbertMeasures

/-- The actual Kontorovich–Lebedev synthesis extends to an isometry of the exact weighted L² spaces. -/
def embedding : Hspec →ₗᵢ[ℂ] Hspace :=
  KLCompactLinear.synthesis.extendOfIsometry dense_spectral KLCompactLinear.norm_synthesis

theorem embedding_toLp (f : core) : embedding (toLp spectral f) = KLCompactLinear.synthesis f :=
  LinearMap.extendOfIsometry_eq _ _ _ _

/-- Polarized compact-packet pairing, derived from the genuine norm identity and complex linearity. -/
theorem inner_compact (f g : core) :
    inner ℂ (KLCompactLinear.synthesis f) (KLCompactLinear.synthesis g) =
      inner ℂ (toLp spectral f) (toLp spectral g) := by
  rw [← embedding_toLp, ← embedding_toLp]
  exact embedding.inner_map_map _ _

/-- Uniqueness uses the proved density of actual compact positive spectral packets. -/
theorem embedding_unique (J : Hspec →ₗᵢ[ℂ] Hspace)
    (hJ : ∀ f : core, J (toLp spectral f) = KLCompactLinear.synthesis f) : J = embedding := by
  apply LinearIsometry.coe_injective
  exact dense_spectral.equalizer J.continuous embedding.continuous
    (funext fun f => (hJ f).trans (embedding_toLp f).symm)

/-- Hilbert adjoint of the genuine synthesis extension. Its integral representation is proved next. -/
def forward : Hspace →L[ℂ] Hspec := embedding.toContinuousLinearMap.adjoint

/-- True inversion on synthesized vectors; this does not assert dense spatial range. -/
theorem forward_embedding (F : Hspec) : forward (embedding F) = F := by
  have h := congrArg (fun A : Hspec →L[ℂ] Hspec => A F) embedding.adjoint_comp_self
  exact h

theorem adjoint_comp_self : forward ∘L embedding.toContinuousLinearMap = 1 :=
  embedding.adjoint_comp_self

theorem norm_forward_le (F : Hspace) : ‖forward F‖ ≤ ‖F‖ := by
  have h : ‖embedding.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  calc
    ‖forward F‖ ≤ ‖forward‖ * ‖F‖ := forward.le_opNorm F
    _ ≤ 1 * ‖F‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (ContinuousLinearMap.adjoint.norm_map _).le.trans h
    _ = ‖F‖ := one_mul _

end DirichletWeylBound.KLHilbertIsometry
