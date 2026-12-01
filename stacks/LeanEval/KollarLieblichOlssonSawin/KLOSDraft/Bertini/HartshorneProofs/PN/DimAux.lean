module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Irreducible
import StacksFrontier.RingTheory.Equidimensional.FlatLocal
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

set_option maxSynthPendingDepth 3

/-!
# Topological and algebraic dimension helpers

General facts used for `Dim.lean`: preimages of irreducible sets under inducing maps, the
dimension of a finite union of subspaces (as the supremum), and `dim R/I` as the supremum of
`dim R/q` over the minimal primes `q` of `I` in a Noetherian ring.

## Main results
* `KLOS.Bertini.Hartshorne.PN.isIrreducible_preimage_of_isInducing` : irreducible subsets of the
  range of an inducing map have irreducible preimage.
* `KLOS.Bertini.Hartshorne.PN.topologicalKrullDim_iUnion` : the dimension of a finite union.
* `KLOS.Bertini.Hartshorne.PN.ringKrullDim_quotient_eq_iSup_minimalPrimes` : `dim R/I` is the
  supremum of `dim R/q` over minimal primes `q` of `I`.
-/

@[expose] public noncomputable section

open TopologicalSpace Order

namespace KLOS.Bertini.Hartshorne.PN

/-- An irreducible set contained in the range of an inducing map has irreducible preimage. -/
theorem isIrreducible_preimage_of_isInducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : Y → X} (hf : Topology.IsInducing f) {V : Set X} (hV : IsIrreducible V)
    (hVr : V ⊆ Set.range f) : IsIrreducible (f ⁻¹' V) := by
  obtain ⟨x, hx⟩ := hV.nonempty
  obtain ⟨y, rfl⟩ := hVr hx
  refine ⟨⟨y, hx⟩, ?_⟩
  intro u v hu hv ⟨a, haV, haU⟩ ⟨b, hbV, hbU⟩
  obtain ⟨u', hu', rfl⟩ := hf.isOpen_iff.1 hu
  obtain ⟨v', hv', rfl⟩ := hf.isOpen_iff.1 hv
  obtain ⟨z, hzV, hzu, hzv⟩ := hV.2 u' v' hu' hv' ⟨f a, haV, haU⟩ ⟨f b, hbV, hbU⟩
  obtain ⟨w, rfl⟩ := hVr hzV
  exact ⟨w, hzV, hzu, hzv⟩

theorem IrreducibleCloseds.exists_le_of_subset_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (Z : ι → Set X) (hZ : ∀ i, IsClosed (Z i)) {V : Set X} (hV : IsIrreducible V)
    (h : V ⊆ ⋃ i, Z i) : ∃ i, V ⊆ Z i := by
  classical
  have := Fintype.ofFinite ι
  have h1 := (isIrreducible_iff_sUnion_isClosed.1 hV) (Finset.univ.image Z)
    (by simpa using fun i => hZ i) (by simpa using h)
  obtain ⟨z, hz, hVz⟩ := h1
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz
  obtain ⟨i, rfl⟩ := hz
  exact ⟨i, hVz⟩

theorem topologicalKrullDim_iUnion {X ι : Type*} [TopologicalSpace X] [Finite ι]
    (Z : ι → Set X) (hZ : ∀ i, IsClosed (Z i)) :
    topologicalKrullDim (↥(⋃ i, Z i)) = ⨆ i, topologicalKrullDim (Z i) := by
  apply le_antisymm
  · set A : Set X := ⋃ i, Z i
    rw [topologicalKrullDim, Order.krullDim]
    refine iSup_le fun p => ?_
    have hA : IsClosed A := isClosed_iUnion_of_finite hZ
    set g := IrreducibleCloseds.map (Subtype.val : A → X) continuous_subtype_val
    have hg : StrictMono g := IrreducibleCloseds.map_strictMono_of_isInducing Topology.IsInducing.subtypeVal
    have hgA : ∀ T : IrreducibleCloseds A, (g T : Set X) ⊆ A := fun T =>
      closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2) hA
    obtain ⟨i, hi⟩ := IrreducibleCloseds.exists_le_of_subset_iUnion Z hZ
      (g p.last).isIrreducible' (hgA p.last)
    have hle : ∀ k, (g (p k) : Set X) ⊆ Z i := fun k =>
      (SetLike.coe_subset_coe.2 (hg.monotone (p.monotone (Fin.le_last k)))).trans hi
    have hirr : ∀ k, IsIrreducible ((Subtype.val : Z i → X) ⁻¹' (g (p k) : Set X)) := fun k =>
      isIrreducible_preimage_of_isInducing Topology.IsInducing.subtypeVal
        (g (p k)).isIrreducible' (by rw [Subtype.range_coe]; exact hle k)
    let q : LTSeries (IrreducibleCloseds (Z i)) :=
      { length := p.length
        toFun := fun k => ⟨(Subtype.val : Z i → X) ⁻¹' (g (p k) : Set X), hirr k,
          (g (p k)).isClosed.preimage continuous_subtype_val⟩
        step := fun k => by
          have h1 : g (p k.castSucc) < g (p k.succ) := hg (p.step k)
          rw [← SetLike.coe_ssubset_coe] at h1
          show (_ : IrreducibleCloseds (Z i)) < _
          rw [← SetLike.coe_ssubset_coe]
          refine ⟨fun x hx => h1.1 hx, fun h => h1.2 ?_⟩
          intro x hx
          have hx' : x ∈ Z i := hle k.succ hx
          exact h (show (⟨x, hx'⟩ : Z i) ∈ _ from hx) }
    exact (LTSeries.length_le_krullDim q).trans (le_iSup (fun i => topologicalKrullDim (Z i)) i)
  · refine iSup_le fun i => ?_
    have h : Z i ⊆ ⋃ i, Z i := Set.subset_iUnion Z i
    exact (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

/-- `dim R/I` is the supremum of `dim R/q` over the minimal primes `q` of `I`. -/
theorem ringKrullDim_quotient_eq_iSup_minimalPrimes {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) :
    ringKrullDim (R ⧸ I) = ⨆ q : I.minimalPrimes, ringKrullDim (R ⧸ q.1) := by
  have hfin : Finite I.minimalPrimes := (Ideal.finite_minimalPrimes_of_isNoetherianRing R I).to_subtype
  have hU : PrimeSpectrum.zeroLocus (I : Set R) =
      ⋃ q : I.minimalPrimes, PrimeSpectrum.zeroLocus (q.1 : Set R) := by
    ext p
    simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_iUnion, SetLike.coe_subset_coe]
    constructor
    · intro h
      obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le h
      exact ⟨⟨q, hq⟩, hqp⟩
    · rintro ⟨q, hq⟩
      exact q.2.1.2.trans hq
  rw [← topologicalKrullDim_zeroLocus, hU,
    topologicalKrullDim_iUnion _ (fun q => PrimeSpectrum.isClosed_zeroLocus _)]
  exact iSup_congr fun q => topologicalKrullDim_zeroLocus q.1

end KLOS.Bertini.Hartshorne.PN

end
