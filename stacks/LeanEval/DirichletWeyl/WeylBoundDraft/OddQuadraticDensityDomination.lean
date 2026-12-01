module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticSelectedDensityEven
public import LeanEval.DirichletWeyl.WeylBoundDraft.OddAtomDensityReal
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalDistinguishedAtoms

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OddQuadraticDensityDomination
open Classical Complex BoundaryFixedScalarExpansion CompositeBoundaryAtomRows
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma level_ne_one (hne : χ≠1) : q≠1 := by
  intro hq
  subst q
  exact hne (Subsingleton.elim _ _)

/-- Exact scalar conversion for an even selected density: only one channel is used. -/
lemma half_scalar (z : ℂ) : (4*Real.pi:ℂ)⁻¹*(z+z)=(2*Real.pi:ℂ)⁻¹*z := by
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

variable (hq : q.IsCubeFree') (ho : Odd q) (hprim : χ.IsPrimitive) (hχ : χ^2=1) (hne : χ≠1)
    [instAtoms : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}]
include hq ho hprim hχ hne

/-- Original positive-half LOW density dominates its quadratic subtraction, by the single
actual all-transverse atom. There is no second distinguished channel assumption. -/
lemma low (T t : ℝ) (ht : 0<t) :
    ((4*Real.pi:ℂ)⁻¹*(InfiniteWeightedAFESpectral.sixth T χ t+
      InfiniteWeightedAFESpectral.sixth T χ (-t))).re≤
        (AllCuspInfiniteAFEDensity.low χ T t).re := by
  have hn := level_ne_one χ hne
  have hq1 : 1<q := by have := NeZero.pos q; omega
  let A : Σ ψ : DirichletCharacter ℂ q,{K : ZMod q×ZMod q→ℂ // FixedAtom χ ψ K} :=
    ⟨χ^2,transverseRow χ,OddCompositeBoundaryAtoms.transverse_fixed hq ho χ hprim⟩
  have H := OddAtomDensityReal.low_one_le χ hq ho hprim hn T t A
  change (∑' p,AllCuspAFEAtomDensity.lowTerm χ (χ^2) (transverseRow χ)
    (BoundaryFiniteNorm.squared (transverseRow χ)) T p t).re≤_ at H
  rw [OriginalDistinguishedAtoms.transverse_low hq1 χ hprim,ite_eq_left ht] at H
  rw [QuadraticSelectedDensityEven.low χ hχ,half_scalar]
  exact H

lemma short (T Δ t : ℝ) (ht : 0<t) :
    ((4*Real.pi:ℂ)⁻¹*(InfiniteWeightedShortAFESpectral.sixth T Δ χ t+
      InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t))).re≤
        (AllCuspInfiniteAFEDensity.short χ T Δ t).re := by
  have hn := level_ne_one χ hne
  have hq1 : 1<q := by have := NeZero.pos q; omega
  let A : Σ ψ : DirichletCharacter ℂ q,{K : ZMod q×ZMod q→ℂ // FixedAtom χ ψ K} :=
    ⟨χ^2,transverseRow χ,OddCompositeBoundaryAtoms.transverse_fixed hq ho χ hprim⟩
  have H := OddAtomDensityReal.short_one_le χ hq ho hprim hn T Δ t A
  change (∑' p,AllCuspAFEAtomDensity.shortTerm χ (χ^2) (transverseRow χ)
    (BoundaryFiniteNorm.squared (transverseRow χ)) T Δ p t).re≤_ at H
  rw [OriginalDistinguishedAtoms.transverse_short hq1 χ hprim,ite_eq_left ht] at H
  rw [QuadraticSelectedDensityEven.short χ hχ,half_scalar]
  exact H

end DirichletWeylBound.OddQuadraticDensityDomination
