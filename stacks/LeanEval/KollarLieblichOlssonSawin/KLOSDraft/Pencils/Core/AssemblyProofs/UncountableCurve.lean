module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.UncountableDim
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import StacksFrontier.AlgebraicGeometry.Properties.NoetherianClosedPoints
import StacksFrontier.Topology.Dimension.Euclidean

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for `Core/Uncountable.lean` (N-U2)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical TopologicalSpace

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem genericPoint_notMem_of_isClosed [IrreducibleSpace X] {Z : Set X} (hZ : IsClosed Z)
    (hZ' : Z ≠ Set.univ) : genericPoint X ∉ Z := fun h => hZ' (by
  have := hZ.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr h)
  rw [(genericPoint_spec X).def] at this
  exact Set.univ_subset_iff.mp this)

theorem exists_curve_through (hX : NPVar X k f) (hdim : 1 ≤ topologicalKrullDim X) {x : X}
    (hx : IsClosed ({x} : Set X)) {Z : Set X} (hZ : IsClosed Z) (hZ' : Z ≠ Set.univ) :
    ∃ c : X, height c = 1 ∧ x ∈ closure {c} ∧ c ∉ Z := by
  haveI := hX.irreducible
  haveI := hX.isIntegral
  haveI := hX.isProper
  haveI := hX.isLocallyNoetherian
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  haveI : QuasiCompact f := inferInstance
  have hη : genericPoint X ∉ Z := genericPoint_notMem_of_isClosed hZ hZ'
  have hηx : genericPoint X ≠ x := by
    intro h
    have hsub : Subsingleton X := ⟨fun a b => by
      have ha : a ∈ closure {genericPoint X} := by rw [(genericPoint_spec X).def]; trivial
      have hb : b ∈ closure {genericPoint X} := by rw [(genericPoint_spec X).def]; trivial
      rw [h, hx.closure_eq] at ha hb
      rw [ha, hb]⟩
    have := topologicalKrullDim_eq_zero_of_t2Space X
    rw [this] at hdim
    exact absurd hdim (by norm_num)
  obtain ⟨q, hq1, hq2⟩ := nonempty_inter_closedPoints
    (Z := (Z ∪ {x})ᶜ) ⟨genericPoint X, by simp [hη, hηx]⟩
    (hZ.union hx).isOpen_compl.isLocallyClosed
  have hq : IsClosed ({q} : Set X) := mem_closedPoints_iff.mp hq2
  have hqZ : q ∉ Z := fun h => hq1 (Or.inl h)
  have hqx : q ≠ x := fun h => hq1 (Or.inr h)
  obtain ⟨C, hC1, hxC, hqC⟩ := Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem f
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩ (p := x) (q := q) (by simp) (by simp) hx hq hqx.symm
  have hgen := C.isIrreducible'.isGenericPoint_genericPoint C.isClosed'
  set c := C.isIrreducible'.genericPoint with hc
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 := Stacks.Algebraization.CurveThroughPoints.topologicalKrullDim_eq_height C
    rw [hC1] at h1
    have h2 : Order.height C = Order.height c := by
      let : PartialOrder X := specializationOrder X
      exact (Order.height_orderIso (irreducibleSetEquivPoints (α := X)) C).symm
    rw [← h2]
    exact_mod_cast h1.symm
  · rw [hgen.def]; exact hxC
  · intro hcZ
    have : closure {c} ⊆ Z := hZ.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hcZ)
    rw [hgen.def] at this
    exact hqZ (this hqC)

end KLOS.Pcore

end
