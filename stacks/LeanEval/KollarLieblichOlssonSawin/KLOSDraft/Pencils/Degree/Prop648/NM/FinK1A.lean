module

public import StacksFrontier.AlgebraicGeometry.EulerCharAdditivity.Basic
public import StacksFrontier.AlgebraicGeometry.CohomologyShiftInjectivity.Basic
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper

set_option maxSynthPendingDepth 3

/-!
# Cohomological helpers: sections surjectivity from injectivity on `H¹`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.P648.NM

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- For a short exact sequence, injectivity of `H¹(f)` makes `H⁰(g)` surjective. -/
theorem surjective_h0_of_injective_h1 {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hinj : Function.Injective (cohomologyOverFieldMap k f S.f 1)) :
    Function.Surjective (cohomologyOverFieldMap k f S.g 0) := by
  obtain ⟨d, -, -, hex₂, hex₃⟩ := exists_cohomologyOverField_longExactSequence k f hS
  intro b
  have hd : d 0 b = 0 := by
    apply hinj
    rw [map_zero]
    exact (hex₃ 0 (d 0 b)).mpr ⟨b, rfl⟩
  exact (hex₂ 0 b).mp hd

/-- For a short exact sequence, surjectivity of `H¹(f)` follows from vanishing of `H¹` of the
third term. -/
theorem surjective_h1_of_isZero_h1 {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h : IsZero (cohomologyOverField k f S.X₃ 1)) :
    Function.Surjective (cohomologyOverFieldMap k f S.f 1) := by
  obtain ⟨d, -, hex₁, -, -⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have hsub : Subsingleton (cohomologyOverField k f S.X₃ 1) :=
    ModuleCat.subsingleton_of_isZero h
  intro b
  refine (hex₁ 1 b).mp ?_
  exact Subsingleton.elim _ _

/-- Surjectivity on `H⁰` gives surjectivity on global sections. -/
theorem surjective_app_top_of_surjective_h0 {F G : X.Modules} (φ : F ⟶ G)
    (h : Function.Surjective (cohomologyOverFieldMap k f φ 0)) :
    Function.Surjective (φ.app ⊤) := by
  intro b
  obtain ⟨c, hc⟩ := h ((cohomologyOverFieldZeroEquivSections k f G).symm b)
  refine ⟨cohomologyOverFieldZeroEquivSections k f F c, ?_⟩
  rw [← cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap, hc]
  exact (cohomologyOverFieldZeroEquivSections k f G).apply_symm_apply b

end KLOS.P648.NM

end
