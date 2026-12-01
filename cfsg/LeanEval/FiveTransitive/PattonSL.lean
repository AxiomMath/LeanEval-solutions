module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.GroupTheory.Index
public import LeanEval.FiveTransitive.PattonAsm

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Patton

variable {F : Type} [Field F] [Fintype F] {r : ℕ}

/-- The pullback of a subgroup of `PSL` to `SL` along the quotient map. -/
def pslPull (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin (r + 2)) F)) :
    Subgroup (SL r F) :=
  H.comap (QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin (r + 2)) F)))

theorem pslPull_index (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin (r + 2)) F)) :
    (pslPull H).index = H.index :=
  Subgroup.index_comap_of_surjective H (QuotientGroup.mk'_surjective _)

theorem pslPull_ne_top {H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin (r + 2)) F)}
    (hH : H ≠ ⊤) : pslPull H ≠ ⊤ := by
  intro h
  apply hH
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin (r + 2)) F)) x
  have : y ∈ pslPull H := by rw [h]; trivial
  exact this

/-- Weak Patton for `PSL(r+2,F)`, `r ≥ 1`: either the bound `q^d - q ≤ m (q-1)` holds or `V` is
semiregular on the cosets of the pullback of `H`. -/
theorem psl_index_ge_or_semiregular (hr : 1 ≤ r)
    (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin (r + 2)) F)) (hH : H ≠ ⊤) :
    Fintype.card F ^ (r + 2) - Fintype.card F ≤ H.index * (Fintype.card F - 1) ∨
      SemiregularV (pslPull H) := by
  rw [← pslPull_index]
  exact sl_index_ge_or_semiregular hr _ (pslPull_ne_top hH)

/-- Weak Patton bound for `PSL(r+2,F)`, `r ≥ 3` (`d ≥ 5`). -/
theorem psl_index_ge_weak (hr : 3 ≤ r)
    (H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin (r + 2)) F)) (hH : H ≠ ⊤) :
    Fintype.card F ^ (r + 2) - Fintype.card F ≤ H.index * (Fintype.card F - 1) := by
  rw [← pslPull_index]
  exact sl_index_ge_weak hr _ (pslPull_ne_top hH)

end CFSG.Applications.LeanEval.FiveTransitive
