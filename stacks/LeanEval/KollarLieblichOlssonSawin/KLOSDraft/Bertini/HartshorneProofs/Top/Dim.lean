module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Homeomorph.Defs

set_option maxSynthPendingDepth 3

/-!
# Topological Krull dimension: monotonicity and finite unions of closed sets
-/

@[expose] public noncomputable section

open Order TopologicalSpace

namespace KLOS.Bertini

theorem topologicalKrullDim_mono {X : Type*} [TopologicalSpace X] {S S' : Set X} (h : S ⊆ S') :
    topologicalKrullDim S ≤ topologicalKrullDim S' :=
  (Topology.IsEmbedding.inclusion h).isInducing.topologicalKrullDim_le

theorem topologicalKrullDim_empty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    topologicalKrullDim X = ⊥ := by
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_bot_iff]
  exact ⟨fun s => (s.2.nonempty.elim fun x _ => (IsEmpty.false x).elim)⟩

theorem topologicalKrullDim_univ (X : Type*) [TopologicalSpace X] :
    topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X :=
  (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq

theorem isIrreducible_preimage_val {X : Type*} [TopologicalSpace X] {A S : Set X}
    (hS : IsIrreducible S) (h : S ⊆ A) : IsIrreducible (Subtype.val ⁻¹' S : Set A) := by
  obtain ⟨x, hx⟩ := hS.nonempty
  refine ⟨⟨⟨x, h hx⟩, hx⟩, ?_⟩
  intro u v hu hv ⟨a, haS, hau⟩ ⟨b, hbS, hbv⟩
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.mp hv
  obtain ⟨z, hz, hzu, hzv⟩ := hS.2 u' v' hu' hv' ⟨a, haS, hau⟩ ⟨b, hbS, hbv⟩
  exact ⟨⟨z, h hz⟩, hz, hzu, hzv⟩

/-- A space covered by finitely many closed subspaces of dimension `≤ b` has dimension `≤ b`. -/
theorem topologicalKrullDim_le_of_closed_cover {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    [Finite ι] (B : ι → Set Y) (hB : ∀ i, IsClosed (B i)) (hcov : ⋃ i, B i = Set.univ)
    (b : WithBot ℕ∞) (hb : ∀ i, topologicalKrullDim (B i) ≤ b) : topologicalKrullDim Y ≤ b := by
  unfold topologicalKrullDim at *
  unfold Order.krullDim
  refine iSup_le fun p => ?_
  have hirr := p.last.isIrreducible
  haveI := Fintype.ofFinite ι
  classical
  obtain ⟨z, hz, hsub⟩ := isIrreducible_iff_sUnion_isClosed.mp hirr
    (Finset.univ.image B) (by simp [hB]) (by
      intro y _
      have : y ∈ ⋃ i, B i := hcov ▸ Set.mem_univ y
      simpa using this)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  have hle : ∀ k, (p k : Set Y) ⊆ B i := fun k x hx => hsub (p.monotone (Fin.le_last k) hx)
  let q : LTSeries (IrreducibleCloseds (B i)) :=
    LTSeries.mk p.length
      (fun k => ⟨Subtype.val ⁻¹' (p k : Set Y),
        isIrreducible_preimage_val (p k).isIrreducible
          (hle k),
        (p k).isClosed.preimage continuous_subtype_val⟩) (by
        intro k l hkl
        have h1 : p k < p l := p.strictMono hkl
        have hl : (p l : Set Y) ⊆ B i := hle l
        have hk : (p k : Set Y) ⊆ B i := hle k
        rw [lt_iff_le_not_ge] at h1 ⊢
        refine ⟨fun x hx => h1.1 hx, fun hle => h1.2 ?_⟩
        intro y hy
        have := hle (show (⟨y, hl hy⟩ : B i) ∈ Subtype.val ⁻¹' (p l : Set Y) from hy)
        exact this)
  exact (LTSeries.length_le_krullDim q).trans (hb i)

/-- A finite union of closed subsets of dimension `≤ b` has dimension `≤ b`. -/
theorem topologicalKrullDim_iUnion_le {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (A : ι → Set X) (hA : ∀ i, IsClosed (A i)) (b : WithBot ℕ∞)
    (hb : ∀ i, topologicalKrullDim (A i) ≤ b) : topologicalKrullDim (⋃ i, A i : Set X) ≤ b := by
  refine topologicalKrullDim_le_of_closed_cover
    (fun i => (Subtype.val ⁻¹' A i : Set (⋃ i, A i : Set X))) (fun i => (hA i).preimage
      continuous_subtype_val) ?_ b fun i => ?_
  · ext ⟨x, hx⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    simpa using hx
  · refine le_trans ?_ (hb i)
    let f : (Subtype.val ⁻¹' A i : Set (⋃ i, A i : Set X)) → A i := fun x => ⟨x.1.1, x.2⟩
    have hf : Continuous f := by fun_prop
    refine Topology.IsInducing.topologicalKrullDim_le (f := f) ?_
    refine Topology.IsInducing.of_comp (g := Subtype.val) hf continuous_subtype_val ?_
    have h2 : Topology.IsInducing
        ((Subtype.val : (⋃ i, A i : Set X) → X) ∘
          (Subtype.val : (Subtype.val ⁻¹' A i : Set (⋃ i, A i : Set X)) → _)) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    exact h2

end KLOS.Bertini

end
