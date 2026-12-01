module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOddResidualCriterion
public import LeanEval.DirichletWeyl.WeylBoundDraft.DistinguishedAtomIndices

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspOddResidualSign
open Complex MeasureTheory BoundaryFixedScalarExpansion
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q.IsCubeFree') (ho : Odd q) (hprim : χ.IsPrimitive) (hχ : χ^2≠1)
include hq ho hprim hχ

/-- The original LOW residual integral is nonnegative for every nonquadratic
primitive character of odd cube-free conductor, using both genuine distinguished channels. -/
theorem low (T : ℝ) (hT : 0<T) :
    0≤(∫ t : ℝ,AllCuspInfiniteAFEResidual.lowDensity χ T t).re := by
  let : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A} :=
    fun ψ=>BoundaryFiniteAtoms.fintype ho χ ψ
  have hq1 : 1<q := (ConductorSelectedChannel.conductor_gt_one χ hχ).trans_le
    (Nat.le_of_dvd (NeZero.pos q) (χ^2).conductor_dvd_level)
  exact AllCuspOddResidualCriterion.low χ hq ho hprim hχ (by omega) T hT
    (fun t ht=>DistinguishedAtomIndices.selected_low_pair hq ho χ hprim hχ T t ht)

/-- The original SHORT residual integral is nonnegative for every nonquadratic
primitive character of odd cube-free conductor, using both genuine distinguished channels. -/
theorem short (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) :
    0≤(∫ t : ℝ,AllCuspInfiniteAFEResidual.shortDensity χ T Δ t).re := by
  let : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A} :=
    fun ψ=>BoundaryFiniteAtoms.fintype ho χ ψ
  have hq1 : 1<q := (ConductorSelectedChannel.conductor_gt_one χ hχ).trans_le
    (Nat.le_of_dvd (NeZero.pos q) (χ^2).conductor_dvd_level)
  exact AllCuspOddResidualCriterion.short χ hq ho hprim hχ (by omega) T Δ hΔ hT
    (fun t ht=>DistinguishedAtomIndices.selected_short_pair hq ho χ hprim hχ T Δ t ht)

end DirichletWeylBound.AllCuspOddResidualSign
