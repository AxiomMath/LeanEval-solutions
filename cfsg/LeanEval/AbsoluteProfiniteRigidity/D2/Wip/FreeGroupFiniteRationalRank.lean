module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-! # Finite rational rank gives finite generation for a free group -/

namespace Submission.FreeGroupFiniteRationalRank

/-- The index type of a finite rational free module is finite. -/
theorem finite_basis_index (ι : Type*) [Module.Finite ℚ (ι →₀ ℚ)] : Finite ι := by
  rcases Module.finite_finsupp_self_iff.mp
    (inferInstance : Module.Finite ℚ (ι →₀ ℚ)) with h | h
  · exact False.elim (not_subsingleton ℚ h)
  · exact h

/-- For an explicitly based free group, finite rational dimension of its
abelianization coordinates forces finite generation. -/
theorem fg_of_basis_finite_rational_rank {ι G : Type*} [Group G]
    (b : FreeGroupBasis ι G) [Module.Finite ℚ (ι →₀ ℚ)] : Group.FG G := by
  let : Finite ι := finite_basis_index ι
  exact Group.fg_of_surjective (f := b.repr.symm.toMonoidHom) b.repr.symm.surjective

/-- The same criterion using the canonical basis chosen by `IsFreeGroup`. -/
theorem fg_of_finite_rational_rank (G : Type*) [Group G] [IsFreeGroup G]
    [Module.Finite ℚ (IsFreeGroup.Generators G →₀ ℚ)] : Group.FG G :=
  fg_of_basis_finite_rational_rank (IsFreeGroup.basis G)

end Submission.FreeGroupFiniteRationalRank
