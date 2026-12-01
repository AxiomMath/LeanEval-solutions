module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ClosedGradientGraph
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ScaledGraphProjection
open ClosedGradientGraph
open scoped Topology
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Scale the value coordinate while leaving the actual gradient coordinate unchanged. -/
def scale (a : ℝ) (ha : a ≠ 0) : ProductSpace H K ≃L[ℂ] ProductSpace H K :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).trans
    (((ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := H))
      (Units.mk0 (a : ℂ) (by exact_mod_cast ha))).prodCongr
        (ContinuousLinearEquiv.refl ℂ K)) |>.trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm

@[simp] theorem first_scale (a : ℝ) (ha : a ≠ 0) (x : ProductSpace H K) :
    first (scale a ha x) = (a : ℂ) • first x := rfl

@[simp] theorem second_scale (a : ℝ) (ha : a ≠ 0) (x : ProductSpace H K) :
    second (scale a ha x) = second x := rfl

theorem inner_scale (a : ℝ) (ha : a ≠ 0) (x y : ProductSpace H K) :
    inner ℂ (scale a ha x) (scale a ha y) =
      (a : ℂ)^2 * inner ℂ (first x) (first y) + inner ℂ (second x) (second y) := by
  change inner ℂ ((a : ℂ) • first x) ((a : ℂ) • first y) +
    inner ℂ (second x) (second y) = _
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

/-- The scaled graph remains a genuine closed Hilbert subspace. -/
def scaled (G : ClosedSubmodule ℂ (ProductSpace H K)) (a : ℝ) (ha : a ≠ 0) :
    ClosedSubmodule ℂ (ProductSpace H K) := G.mapEquiv (scale a ha)

/-- Scaling commutes with closure: this is the closure of the scaled original test graph. -/
theorem scale_graph_closure (D : Submodule ℂ H) (A : D →ₗ[ℂ] K)
    (a : ℝ) (ha : a ≠ 0) :
    (graph D A).map (scale a ha).toLinearMap =
      ((scale a ha).toLinearMap.comp (graphMap D A)).range.topologicalClosure := by
  apply SetLike.ext'
  change (scale a ha) '' closure (Set.range (graphMap D A)) =
    closure (Set.range ((scale a ha) ∘ graphMap D A))
  simpa only [Set.range_comp] using
    (scale (H := H) (K := K) a ha).image_closure
      (Set.range (graphMap D A))

def scaleEquiv (G : ClosedSubmodule ℂ (ProductSpace H K)) (a : ℝ) (ha : a ≠ 0) :
    G ≃L[ℂ] scaled G a ha := (scale a ha).submoduleMap G.toSubmodule

@[simp] theorem scaleEquiv_coe (G : ClosedSubmodule ℂ (ProductSpace H K))
    (a : ℝ) (ha : a ≠ 0) (x : G) :
    (scaleEquiv G a ha x).val = scale a ha x.val := rfl

/-- The forcing vector in the scaled graph projection construction. -/
def forcing (a : ℝ) : H →L[ℂ] ProductSpace H K :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inl ℂ H K).comp ((a : ℂ)⁻¹ • ContinuousLinearMap.id ℂ H))

@[simp] theorem first_forcing (a : ℝ) (f : H) :
    first (forcing (K := K) a f) = (a : ℂ)⁻¹ • f := rfl

@[simp] theorem second_forcing (a : ℝ) (f : H) :
    second (forcing (K := K) a f) = 0 := rfl

variable [CompleteSpace H] [CompleteSpace K]

/-- The variational solution as a vector of the original closed graph. -/
def solution (G : ClosedSubmodule ℂ (ProductSpace H K)) (a : ℝ) (ha : a ≠ 0) : H →L[ℂ] G :=
  (scaleEquiv G a ha).symm.toContinuousLinearMap.comp
    ((scaled G a ha).toSubmodule.orthogonalProjectionOnto.comp (forcing a))

/-- The bounded complex-linear resolvent on the ambient L² space. -/
def resolvent (G : ClosedSubmodule ℂ (ProductSpace H K)) (a : ℝ) (ha : a ≠ 0) : H →L[ℂ] H :=
  first.comp (G.toSubmodule.subtypeL.comp (solution G a ha))

@[simp] theorem scale_solution (G : ClosedSubmodule ℂ (ProductSpace H K))
    (a : ℝ) (ha : a ≠ 0) (f : H) :
    scaleEquiv G a ha (solution G a ha f) =
      (scaled G a ha).toSubmodule.orthogonalProjectionOnto (forcing a f) :=
  (scaleEquiv G a ha).apply_symm_apply _

/-- The exact complex variational equation, linear in the unknown solution. -/
theorem variational (G : ClosedSubmodule ℂ (ProductSpace H K))
    (a : ℝ) (ha : a ≠ 0) (f : H) (v : G) :
    (a : ℂ)^2 * inner ℂ (first v.val) (resolvent G a ha f) +
      inner ℂ (second v.val) (second (solution G a ha f).val) = inner ℂ (first v.val) f := by
  have h := (scaled G a ha).toSubmodule.inner_orthogonalProjectionOnto_eq_of_mem_left
    (scaleEquiv G a ha v) (forcing a f)
  rw [← scale_solution] at h
  change inner ℂ (scale a ha v.val) (scale a ha (solution G a ha f).val) =
    inner ℂ (scale a ha v.val) (forcing a f) at h
  have he (x y : ProductSpace H K) : inner ℂ x y =
      inner ℂ (first x) (first y) + inner ℂ (second x) (second y) := rfl
  simp only [he, first_scale, second_scale, first_forcing, second_forcing,
    inner_smul_left, inner_smul_right, inner_zero_right, add_zero, Complex.conj_ofReal] at h
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  simpa only [← mul_assoc, mul_inv_cancel₀ hn, inv_mul_cancel₀ hn, one_mul, ← pow_two, resolvent,
    ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using h

end DirichletWeylBound.ScaledGraphProjection
