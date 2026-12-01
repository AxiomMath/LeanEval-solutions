module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalCoreEstimate
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalUniformTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticRestrictionCompactness
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CuspidalCompactCriterion
open MeasureTheory CuspidalFormDomain CuspCompactCore CuspidalZeroMode
open scoped ENNReal Topology
variable {q : ℕ} [NeZero q]

/-- Actual compact coordinate restrictions. Their existence must be supplied by original
closed-gradient localization followed by genuine Euclidean Rellich compactness. -/
structure Restrictions (χ : DirichletCharacter ℂ q) (Y : ℝ) where
  realPart : FormDomain χ →L[ℝ] Lp ℝ 2 (volume : Measure ℂ)
  imagPart : FormDomain χ →L[ℝ] Lp ℝ 2 (volume : Measure ℂ)
  compact_real : IsCompactOperator realPart
  compact_imag : IsCompactOperator imagPart
  real_eq : ∀ u, ∀ᵐ w ∂volume.restrict (UpperHalfPlane.coe '' coreCover q Y),
    realPart u w = (representative χ (inclusion χ u) (UpperHalfPlane.ofComplex w)).re
  imag_eq : ∀ u, ∀ᵐ w ∂volume.restrict (UpperHalfPlane.coe '' coreCover q Y),
    imagPart u w = (representative χ (inclusion χ u) (UpperHalfPlane.ofComplex w)).im

/-- Each actual pair of compact local restrictions has a totally bounded graph-ball image. -/
theorem Restrictions.totallyBounded_pair (χ : DirichletCharacter ℂ q) {Y : ℝ}
    (d : Restrictions χ Y) (R : ℝ) :
    TotallyBounded ((fun u => (d.realPart u,d.imagPart u)) '' Metric.closedBall 0 R) := by
  have ha := d.compact_real.isCompact_closure_image_closedBall (f := d.realPart.toLinearMap) R
  have hb := d.compact_imag.isCompact_closure_image_closedBall (f := d.imagPart.toLinearMap) R
  apply (ha.prod hb).totallyBounded.subset
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨subset_closure ⟨u,hu,rfl⟩,subset_closure ⟨u,hu,rfl⟩⟩

/-- Conditional assembly with the genuine local restrictions still explicit. -/
theorem totallyBounded_ball (χ : DirichletCharacter ℂ q)
    (localData : ∀ Y : ℝ, 1 ≤ Y → Restrictions χ Y) {R : ℝ} (hR : 0 ≤ R) :
    TotallyBounded (inclusion χ '' Metric.closedBall 0 R) := by
  let : NormedAddCommGroup (FormDomain χ) := ClosedSubmodule.normedAddCommGroup (closedGraph χ)
  let : NormedSpace ℝ (FormDomain χ) := ClosedSubmodule.normedSpace (closedGraph χ)
  let D (Y : {Y : ℝ // 1 ≤ Y}) :=
    CompactCoreL2Control.density_bound (coreCover q Y.val) (coreCover_compact (q := q) Y.val)
  let C (Y : {Y : ℝ // 1 ≤ Y}) : ℝ := Classical.choose (D Y)
  apply QuadraticRestrictionCompactness.totallyBounded_image
    (inclusion χ).toLinearMap.toAddMonoidHom
    (fun Y : {Y : ℝ // 1 ≤ Y} => (localData Y.val Y.property).realPart)
    (fun Y : {Y : ℝ // 1 ≤ Y} => (localData Y.val Y.property).imagPart) C
    (fun Y u => CuspChartMass.quotientTail (inclusion χ u) Y.val)
    (fun Y => (Classical.choose_spec (D Y)).1) _ _ _ hR
  · intro Y u
    exact CuspidalCoreEstimate.mass_le χ (inclusion χ u) (zero_le_one.trans Y.property)
      (Classical.choose_spec (D Y)).1 (Classical.choose_spec (D Y)).2
      _ _ ((localData Y.val Y.property).real_eq u) ((localData Y.val Y.property).imag_eq u)
  · intro S hS δ hδ
    exact (CuspidalUniformTail.uniformly_small χ hS hδ).elim
      (fun Y h => ⟨⟨Y,h.1⟩,h.2⟩)
  · intro Y S
    exact Restrictions.totallyBounded_pair χ (localData Y.val Y.property) S

/-- The compactness conclusion remains explicitly conditional until genuine local producers
are supplied. It concerns the original cuspidal graph inclusion, without any operator invariance. -/
theorem compact_of_restrictions (χ : DirichletCharacter ℂ q)
    (localData : ∀ Y : ℝ, 1 ≤ Y → Restrictions χ Y) : IsCompactOperator (inclusion χ) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (inclusion χ).toLinearMap
    (r := 1) zero_lt_one).mpr
  exact (totallyBounded_ball χ localData zero_le_one).closure.isCompact_of_isClosed isClosed_closure

end DirichletWeylBound.CuspidalCompactCriterion
