module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S6Proofs.Generic
public import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.DimensionOne
public import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses

set_option maxSynthPendingDepth 3

/-!
# The non-regular locus of a reduced proper curve is finite
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial TopologicalSpace

universe u

namespace KLOS.S893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}

/-- Every point lies below a point of coheight `0`. -/
theorem exists_coheight_zero_ge (x : C) [QuasiSober C] [T0Space C] :
    ∃ c : C, x ≤ c ∧ coheight c = 0 := by
  have hZ := irreducibleComponent_mem_irreducibleComponents x
  obtain ⟨c, hc⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
    isClosed_irreducibleComponent
  refine ⟨c, ?_, coheight_eq_zero.2 ?_⟩
  · have : c ⤳ x := by
      rw [specializes_iff_mem_closure, hc.def]; exact mem_irreducibleComponent
    exact this
  · intro d hd
    have h1 : d ⤳ c := hd
    have hsub : irreducibleComponent x ⊆ closure {d} := by
      rw [← hc.def]
      exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 h1))
        isClosed_closure
    have hcl : closure {d} ⊆ irreducibleComponent x :=
      hZ.2 isIrreducible_singleton.closure hsub
    have : d ∈ closure {c} := by
      rw [hc.def]; exact hcl (subset_closure rfl)
    exact specializes_iff_mem_closure.2 this

theorem topologicalKrullDim_le_one [QuasiSober C] [T0Space C]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1) : topologicalKrullDim C ≤ 1 := by
  rw [topologicalKrullDim]
  rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := C)).symm]
  rw [Order.krullDim_eq_iSup_height, iSup_le_iff]
  intro x
  obtain ⟨c, hxc, hc⟩ := exists_coheight_zero_ge x
  have := (Order.height_mono hxc).trans (hcurve c hc).le
  exact_mod_cast this

theorem finite_nonreg' [CharZero k] [IsReduced C] [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1) : {x : C | ¬ IsRegPt x}.Finite := by
  have _ := isNoetherian_of_isProper (fC := fC)
  have _ : LocallyOfFiniteType fC := inferInstance
  have _ : IsLocallyNoetherian C := inferInstance
  have hopen : IsOpen (regularLocus C) :=
    (Scheme.isJ2_of_locallyOfFiniteType_over_field k fC).isOpen_regularLocus (𝟙 C)
  refine Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset
    (topologicalKrullDim_le_one hcurve) hopen.isClosed_compl ?_
  intro D hD
  exact not_subset_singularLocus_of_mem_irreducibleComponents C hD

end KLOS.S893

end
