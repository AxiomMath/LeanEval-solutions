module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.UncountableCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Defs
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointCodimension
import StacksFrontier.AlgebraicGeometry.Properties.NoetherianClosedPoints
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints
import StacksFrontier.Topology.Jacobson.InfiniteClosedSubset

set_option maxSynthPendingDepth 3

/-!
# Helper lemmas for `Core/Uncountable.lean` (N-U4)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical TopologicalSpace

universe u

namespace KLOS.Pcore

variable {X : Scheme.{u}}

theorem isClosed_singleton_of_height_eq_zero [IsLocallyNoetherian X] {z : X}
    (hz : height z = 0) : IsClosed ({z} : Set X) := by
  have hmin : IsMin z := Order.height_eq_zero.mp hz
  obtain ⟨w, hw, hwc⟩ := nonempty_inter_closedPoints_of_isClosed X
    (Z := closure {z}) ⟨z, subset_closure rfl⟩ isClosed_closure
  have hw' : IsClosed ({w} : Set X) := mem_closedPoints_iff.mp hwc
  have hzw : z ⤳ w := specializes_iff_mem_closure.mpr hw
  have hwz : w ⤳ z := hmin hzw
  have : z ∈ closure ({w} : Set X) := specializes_iff_mem_closure.mp hwz
  rw [hw'.closure_eq] at this
  rw [Set.mem_singleton_iff.mp this]
  exact hw'

theorem finite_of_forall_isClosed_singleton [NoetherianSpace X] {T : Set X} (hT : IsClosed T)
    (h : ∀ t ∈ T, IsClosed ({t} : Set X)) : T.Finite := by
  obtain ⟨S, hS, hTS⟩ := NoetherianSpace.exists_finset_irreducible (⟨T, hT⟩ : Closeds X)
  have hTeq : T = ⋃ W ∈ S, (W : Set X) := by
    have := congrArg (fun W : Closeds X => (W : Set X)) hTS
    simpa [Closeds.coe_finset_sup] using this
  rw [hTeq]
  refine S.finite_toSet.biUnion fun W hW => ?_
  have hWT : (W : Set X) ⊆ T := by rw [hTeq]; exact Set.subset_biUnion_of_mem (u := fun W : Closeds X => (W : Set X)) hW
  obtain ⟨w, hw⟩ := QuasiSober.sober (hS ⟨W, hW⟩) W.isClosed
  have hwT : w ∈ T := hWT hw.mem
  have : (W : Set X) = {w} := by
    rw [← hw.def, (h w hwT).closure_eq]
  rw [this]; exact Set.finite_singleton w

variable {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem coheight_genericPoint [IrreducibleSpace X] : coheight (genericPoint X) = 0 := by
  rw [Order.coheight_eq_zero]
  intro b hb
  have : b = genericPoint X := Stacks.EtaleCohomology.eq_genericPoint_of_specializes X hb
  rw [this]

theorem genericPoint_notMem_tSupp [IrreducibleSpace X] (D : Set (CodimOne X)) :
    genericPoint X ∉ tSupp D := by
  intro h
  simp only [tSupp, Set.mem_iUnion] at h
  obtain ⟨y, -, hy⟩ := h
  have hyη : y.1 = genericPoint X :=
    Stacks.EtaleCohomology.eq_genericPoint_of_specializes X (specializes_iff_mem_closure.mpr hy)
  have := y.2
  rw [hyη, coheight_genericPoint] at this
  exact zero_ne_one this

theorem isClosed_tSupp {D : Set (CodimOne X)} (hD : D.Finite) : IsClosed (tSupp D) :=
  hD.isClosed_biUnion fun _ _ => isClosed_closure

theorem finite_closure_inter [IsLocallyNoetherian X] [NoetherianSpace X] {c : X} (hc : height c = 1)
    {T : Set X} (hT : IsClosed T) (hcT : c ∉ T) : (closure {c} ∩ T).Finite := by
  refine finite_of_forall_isClosed_singleton (isClosed_closure.inter hT) ?_
  rintro t ⟨htc, htT⟩
  refine isClosed_singleton_of_height_eq_zero ?_
  have hne : t ≠ c := fun h => hcT (h ▸ htT)
  have hle : t ≤ c := specializes_iff_mem_closure.mpr htc
  have hlt : t < c := lt_of_le_not_ge hle fun h => hne (Specializes.antisymm h hle).eq
  have hfin : height t < ⊤ := by
    have := Order.height_mono hle
    rw [hc] at this
    exact lt_of_le_of_lt this (by decide)
  have := Order.height_strictMono hlt hfin
  rw [hc] at this
  exact ENat.lt_one_iff_eq_zero.mp this

theorem not_countable_of_isTPencil_aux [Uncountable k] (hX : NPVar X k f)
    (hU3 : ∀ c : X, height c = 1 → ¬ Set.Countable {p : X | IsClosed ({p} : Set X) ∧ p ∈ closure {c}})
    (𝒟 : Set (Set (CodimOne X))) (h𝒟 : IsTPencil 𝒟) : ¬ 𝒟.Countable := by
  intro hc
  haveI := hX.irreducible
  haveI := hX.isIntegral
  haveI := hX.isProper
  haveI := hX.isLocallyNoetherian
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  haveI : CompactSpace X := by
    rw [compactSpace_iff_quasiCompact]
    rw [← Limits.terminal.comp_from f]
    haveI : QuasiCompact f := inferInstance
    infer_instance
  haveI : NoetherianSpace X := noetherianSpace_of_isLocallyNoetherianSpace X
    (isLocallyNoetherianSpace_of_isLocallyNoetherian X)
  have hdim := one_le_dim_of_isTPencil hX h𝒟
  obtain ⟨B, hB⟩ := h𝒟
  obtain ⟨x0, hx0⟩ := exists_isClosed_singleton hX
  obtain ⟨D0, hD0, -⟩ := hB.cover x0 hx0
  have hZ : IsClosed (tSupp D0) := isClosed_tSupp (hB.finite_nonempty D0 hD0).1
  have hZ' : tSupp D0 ≠ Set.univ := fun h =>
    genericPoint_notMem_tSupp D0 (h ▸ Set.mem_univ _)
  obtain ⟨x, ⟨hxZ, hxB⟩, hxc⟩ := nonempty_inter_closedPoints (X := X)
    (Z := tSupp D0 \ B) (by
      have := (hB.connected D0 hD0).nonempty
      exact this)
    (hZ.isLocallyClosed.inter hB.codimTwo.1.isOpen_compl.isLocallyClosed)
  obtain ⟨c, hc1, hxc', hcZ⟩ := exists_curve_through hX hdim (mem_closedPoints_iff.mp hxc) hZ hZ'
  have hcD : ∀ D ∈ 𝒟, c ∉ tSupp D := by
    intro D hD hcD
    by_cases hDD : D = D0
    · exact hcZ (hDD ▸ hcD)
    · have hcl : closure {c} ⊆ tSupp D :=
        (isClosed_tSupp (hB.finite_nonempty D hD).1).closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hcD)
      exact hxB (hB.inter_subset D hD D0 hD0 hDD ⟨hcl hxc', hxZ⟩)
  apply hU3 c hc1
  have hsub : {p : X | IsClosed ({p} : Set X) ∧ p ∈ closure {c}} ⊆
      ⋃ D ∈ 𝒟, (closure {c} ∩ tSupp D) := by
    rintro p ⟨hp, hpc⟩
    obtain ⟨D, hD, hpD⟩ := hB.cover p hp
    exact Set.mem_biUnion hD ⟨hpc, hpD⟩
  refine Set.Countable.mono hsub (hc.biUnion fun D hD => ?_)
  exact (finite_closure_inter hc1 (isClosed_tSupp (hB.finite_nonempty D hD).1) (hcD D hD)).countable

end KLOS.Pcore

end
