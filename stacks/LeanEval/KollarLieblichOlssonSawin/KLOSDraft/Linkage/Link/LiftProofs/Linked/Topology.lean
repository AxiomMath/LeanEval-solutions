module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Divisor

set_option maxSynthPendingDepth 3

/-!
# Topological helpers: codimension-one points of a proper irreducible closed set
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Link.Lift


variable {X : Scheme.{u}} [IsIntegral X]

/-- A codimension-one point lying in a proper irreducible closed subset `Z` of the integral
scheme `X` is the generic point of `Z`: `closure {y} = Z`. -/
theorem closure_eq_of_mem_codimOne {Z : Set X} (hZ : IsClosed Z) (hZi : IsIrreducible Z)
    (hne : Z ≠ Set.univ) (y : CodimOne X) (hy : y.1 ∈ Z) : closure {y.1} = Z := by
  have hg := hZi.isGenericPoint_genericPoint_closure
  rw [hZ.closure_eq] at hg
  set ζ := hZi.genericPoint with hζ
  have hcl : closure {ζ} = Z := hg.def
  have hyζ : y.1 ≤ ζ := by
    refine Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 ?_)
    rw [hcl]; exact hy
  by_cases heq : y.1 = ζ
  · rw [heq, hcl]
  exfalso
  have hnle : ¬ ζ ≤ y.1 := fun h' => heq (((Scheme.le_iff_specializes.1 h').antisymm
    (Scheme.le_iff_specializes.1 hyζ)).eq)
  have hlt : y.1 < ζ := lt_of_le_not_ge hyζ hnle
  have h1 := coheight_add_one_le hlt
  have hy1 : coheight y.1 = 1 := y.2
  have hζmax : IsMax ζ := by
    rw [← coheight_eq_zero]
    rw [hy1] at h1
    have h2 : coheight ζ + 1 ≤ 0 + 1 := by simpa using h1
    have h3 : coheight ζ ≤ 0 := (ENat.add_le_add_iff_right (ENat.coe_ne_top 1)).1 h2
    exact le_antisymm h3 zero_le
  have hη : ζ ≤ genericPoint X := Scheme.le_iff_specializes.2
    (specializes_iff_mem_closure.2 (by rw [(genericPoint_spec X).def]; trivial))
  have hη' : genericPoint X ≤ ζ := hζmax hη
  have hmem : genericPoint X ∈ Z := by
    rw [← hcl]; exact specializes_iff_mem_closure.1 (Scheme.le_iff_specializes.1 hη')
  apply hne
  apply Set.eq_univ_of_univ_subset
  rw [← (genericPoint_spec X).def]
  exact closure_minimal (by simpa using hmem) hZ

end KLOS.Link.Lift

end
