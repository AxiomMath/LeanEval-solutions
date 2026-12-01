module

public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Separation.Basic

set_option maxSynthPendingDepth 3

/-!
# Topological gluing for book 6.5.6 (cluster P-lin)

A finite union of closures of points, each meeting a fixed closure `closure {s}` outside a closed
set `T`, is connected after removing `T`.
-/

@[expose] public noncomputable section

namespace KLOS.Plin

variable {X : Type*} [TopologicalSpace X]

/-- `closure {a} \ T` is preconnected as soon as it is nonempty (it is irreducible with generic
point `a`). -/
theorem isPreconnected_closure_diff {a : X} {T : Set X} (hT : IsClosed T)
    (h : ∃ z ∈ closure ({a} : Set X), z ∉ T) : IsPreconnected (closure ({a} : Set X) \ T) := by
  obtain ⟨z, hz, hzT⟩ := h
  have haT : a ∉ T := fun haT => hzT ((closure_minimal (by simpa using haT) hT) hz)
  have hpre : IsPreirreducible (closure ({a} : Set X) \ T) := by
    intro u v hu hv ⟨x, hxs, hxu⟩ ⟨y, hys, hyv⟩
    have hau : a ∈ u := by
      have := mem_closure_iff.mp hxs.1 u hu hxu
      simpa using this
    have hav : a ∈ v := by
      have := mem_closure_iff.mp hys.1 v hv hyv
      simpa using this
    exact ⟨a, ⟨subset_closure rfl, haT⟩, hau, hav⟩
  exact hpre.isPreconnected

/-- **Gluing.** `(⋃_{a ∈ G} closure a ∪ closure s) \ T` is connected if `s ∉ T`, `T` is closed and
each `closure a` meets `closure s` outside `T`. -/
theorem isConnected_union_diff {ι : Type*} (G : Set ι) (g : ι → X) (s : X) (T : Set X) (hT : IsClosed T) (hs : s ∉ T)
    (hz : ∀ a ∈ G, ∃ z ∈ closure ({g a} : Set X) ∩ closure ({s} : Set X), z ∉ T) :
    IsConnected (((⋃ a ∈ G, closure ({g a} : Set X)) ∪ closure ({s} : Set X)) \ T) := by
  have hP0 : IsPreconnected (closure ({s} : Set X) \ T) :=
    isPreconnected_closure_diff hT ⟨s, subset_closure rfl, hs⟩
  have hs0 : s ∈ closure ({s} : Set X) \ T := ⟨subset_closure rfl, hs⟩
  refine ⟨⟨s, Or.inr (subset_closure rfl), hs⟩, ?_⟩
  have key : ((⋃ a ∈ G, closure ({g a} : Set X)) ∪ closure ({s} : Set X)) \ T =
      ⋃₀ ({closure ({s} : Set X) \ T} ∪
        {Q | ∃ a ∈ G, Q = (closure ({s} : Set X) \ T) ∪ (closure ({g a} : Set X) \ T)}) := by
    ext x
    simp only [Set.mem_diff, Set.mem_union, Set.mem_iUnion, Set.mem_sUnion, Set.mem_singleton_iff,
      Set.mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨(⟨a, ha, hxa⟩ | hxs), hxT⟩
      · exact ⟨_, Or.inr ⟨a, ha, rfl⟩, Or.inr ⟨hxa, hxT⟩⟩
      · exact ⟨_, Or.inl rfl, hxs, hxT⟩
    · rintro ⟨Q, (rfl | ⟨a, ha, rfl⟩), hxQ⟩
      · exact ⟨Or.inr hxQ.1, hxQ.2⟩
      · rcases hxQ with ⟨hxs, hxT⟩ | ⟨hxa, hxT⟩
        · exact ⟨Or.inr hxs, hxT⟩
        · exact ⟨Or.inl ⟨a, ha, hxa⟩, hxT⟩
  rw [key]
  refine isPreconnected_sUnion s _ ?_ ?_
  · rintro Q (rfl | ⟨a, ha, rfl⟩)
    · exact hs0
    · exact Or.inl hs0
  · rintro Q (rfl | ⟨a, ha, rfl⟩)
    · exact hP0
    · obtain ⟨z, hz1, hzT⟩ := hz a ha
      have hPa : IsPreconnected (closure ({g a} : Set X) \ T) :=
        isPreconnected_closure_diff hT ⟨z, hz1.1, hzT⟩
      exact hP0.union z ⟨hz1.2, hzT⟩ ⟨hz1.1, hzT⟩ hPa
end KLOS.Plin

end
