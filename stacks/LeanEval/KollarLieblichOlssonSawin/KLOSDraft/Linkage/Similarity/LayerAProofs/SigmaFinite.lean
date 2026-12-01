module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Sigma
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.DepthSch
public import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses
public import StacksFrontier.AlgebraicGeometry.Properties.Regular

set_option maxSynthPendingDepth 3

/-!
# Layer A: finiteness of `Σ(Y)`

Closed subsets of Noetherian spaces have finitely many minimal points, every point specializes from
a minimal point, minimal points of a reduced scheme are regular, and `Σ(Y)` is finite for a reduced
scheme of finite type over a field (book 8.3.3), using that the non-`S₂` locus is finite.

## Main results
* `KLOS.Lsim.finite_isMinPt` : finitely many minimal points in a closed set.
* `KLOS.Lsim.exists_isMinPt_specializes` : every point is a specialization of a minimal point.
* `KLOS.Lsim.isRegular_of_minPt` : minimal points of a reduced scheme have regular stalks.
* `KLOS.Lsim.finite_notDepthOK` : finitely many points where `DepthOK` fails.
* `KLOS.Lsim.finite_sigma_of_finite_notDepthOK` : `Σ(Y)` is finite.

## References
* EGA IV, 5.11 and 6.11 (as cited in the declaration docstrings).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS.Lsim

variable {Y : Scheme.{u}}

/-- In a Noetherian scheme a closed set has finitely many minimal points. -/
theorem finite_isMinPt [NoetherianSpace Y]
    (S : Set Y) (hS : IsClosed S) : {x | IsMinPt S x}.Finite := by
  haveI : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
  have hfin : (irreducibleComponents S).Finite := NoetherianSpace.finite_irreducibleComponents
  have gen : ∀ x : {x // IsMinPt S x},
      IsGenericPoint (⟨x.1, x.2.1⟩ : S) (irreducibleComponent (⟨x.1, x.2.1⟩ : S)) := by
    intro x
    obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := (⟨x.1, x.2.1⟩ : S)))
      isClosed_irreducibleComponent
    have hηx : η ⤳ (⟨x.1, x.2.1⟩ : S) := hη.specializes (mem_irreducibleComponent (x := (⟨x.1, x.2.1⟩ : S)))
    have : η.1 = x.1 := x.2.2 η.1 η.2 (hηx.map continuous_subtype_val)
    have : η = ⟨x.1, x.2.1⟩ := Subtype.ext this
    exact this ▸ hη
  let g : {x // IsMinPt S x} → irreducibleComponents S := fun x =>
    ⟨irreducibleComponent (⟨x.1, x.2.1⟩ : S), irreducibleComponent_mem_irreducibleComponents _⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have h1 := gen x
    have h2 := gen y
    have hset : irreducibleComponent (⟨x.1, x.2.1⟩ : S) = irreducibleComponent (⟨y.1, y.2.1⟩ : S) :=
      congrArg Subtype.val hxy
    rw [hset] at h1
    exact Subtype.ext (Subtype.mk.inj (h1.eq h2))
  haveI : Finite (irreducibleComponents S) := hfin.to_subtype
  have : Finite {x // IsMinPt S x} := Finite.of_injective g hg
  exact Set.finite_coe_iff.1 this

theorem exists_isMinPt_specializes (b : Y) : ∃ η : Y, IsMinPt Set.univ η ∧ η ⤳ b := by
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := b))
    isClosed_irreducibleComponent
  refine ⟨η, ⟨trivial, fun z _ hzη => ?_⟩, hη.specializes (mem_irreducibleComponent (x := b))⟩
  have h1 : closure {η} ⊆ closure {z} := (specializes_iff_closure_subset.1 hzη)
  have hmax : irreducibleComponent b ∈ irreducibleComponents Y :=
    irreducibleComponent_mem_irreducibleComponents b
  have h2 : closure {z} ≤ irreducibleComponent b := by
    refine hmax.2 isIrreducible_singleton.closure ?_
    rw [← hη.def]; exact h1
  have hz : z ∈ irreducibleComponent b := h2 (subset_closure rfl)
  have : closure {η} = irreducibleComponent b := hη.def
  have hηz : η ⤳ z := hη.specializes hz
  exact (hzη.antisymm hηz).eq

theorem exists_isMinPt_specializes_of_mem (S : Set Y) (hS : IsClosed S) {x : Y} (hx : x ∈ S) :
    ∃ η : Y, IsMinPt S η ∧ η ⤳ x := by
  haveI : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
  set x' : S := ⟨x, hx⟩
  obtain ⟨η, hη⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x'))
    isClosed_irreducibleComponent
  refine ⟨η.1, ⟨η.2, fun z hz hzη => ?_⟩,
    (hη.specializes (mem_irreducibleComponent (x := x'))).map continuous_subtype_val⟩
  set z' : S := ⟨z, hz⟩
  have hzη' : z' ⤳ η := (Topology.IsInducing.subtypeVal.specializes_iff).1 hzη
  have h1 : closure {η} ⊆ closure {z'} := specializes_iff_closure_subset.1 hzη'
  have hmax : irreducibleComponent x' ∈ irreducibleComponents S :=
    irreducibleComponent_mem_irreducibleComponents x'
  have h2 : closure {z'} ≤ irreducibleComponent x' := by
    refine hmax.2 isIrreducible_singleton.closure ?_
    rw [← hη.def]; exact h1
  have hz2 : z' ∈ irreducibleComponent x' := h2 (subset_closure rfl)
  have hηz : η ⤳ z' := hη.specializes hz2
  exact congrArg Subtype.val (hzη'.antisymm hηz).eq

theorem isRegular_of_minPt [IsReduced Y] [IsLocallyNoetherian Y] {z : Y}
    (hz : IsMinPt Set.univ z) : IsRegularLocalRing (Y.presheaf.stalk z) := by
  have hd := (ringKrullDim_stalk_eq_zero_iff z).2 hz
  haveI : Ring.KrullDimLE 0 (Y.presheaf.stalk z) := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hd
  have hf : IsField (Y.presheaf.stalk z) := Ring.KrullDimLE.isField_of_isReduced
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hf]
  simpa using ringKrullDim_nonneg_of_nontrivial (R := Y.presheaf.stalk z)

/-- **Primitive (excellence / S₂ locus).** For a reduced scheme of finite type over a field the set
of points where the inequality `min(2, dim 𝒪_y) ≤ depth 𝒪_y` fails is finite (these are the
associated points of the non-`S₂` locus; EGA IV 6.11, 5.11). -/
theorem finite_notDepthOK {k : Type u} [Field k] [IsReduced Y] [IsLocallyNoetherian Y]
    [CompactSpace Y] (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    {y | ¬ DepthOK Y y}.Finite := by
  haveI : IsNoetherian Y := ⟨⟩
  have hJ := Scheme.isJ2_of_locallyOfFiniteType_over_field k g
  have hopen : IsOpen (regularLocus Y) := hJ.isOpen_regularLocus (𝟙 Y)
  exact finite_notDepthOK_of_local (exists_open_depthOK hopen)

theorem finite_sigma_of_finite_notDepthOK {k : Type u} [Field k] [IsReduced Y]
    [IsLocallyNoetherian Y] [CompactSpace Y] (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    (hC : {y | ¬ DepthOK Y y}.Finite) : (Sigma Y).Finite := by
  haveI : IsNoetherian Y := ⟨⟩
  have hJ := Scheme.isJ2_of_locallyOfFiniteType_over_field k g
  have hopen : IsOpen (regularLocus Y) := hJ.isOpen_regularLocus (𝟙 Y)
  have hA := finite_isMinPt (Set.univ : Set Y) isClosed_univ
  have hB := finite_isMinPt (regularLocus Y)ᶜ hopen.isClosed_compl
  refine (hA.union (hB.union hC)).subset ?_
  intro y hy
  rcases hy with h0 | ⟨hd, hr⟩ | hdep
  · exact Or.inl ((ringKrullDim_stalk_eq_zero_iff y).1 h0)
  · refine Or.inr (Or.inl ⟨hr, fun z hz hzy => ?_⟩)
    by_contra hne
    exact hz (isRegular_of_minPt (isMinPt_univ_of_specializes_of_ne hd hzy hne))
  · exact Or.inr (Or.inr hdep)

end KLOS.Lsim

end
