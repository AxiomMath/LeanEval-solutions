module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

/-!
# A countable compact cover forces a countable-index subgroup to be open

The quotient here is algebraic: it need not be Hausdorff or discrete.
The hypothesis on the subgroup is the substantive descriptive-set input.
In the strong-completeness application it comes from finite products of powers;
countability of the quotient remains a separate finite-group obligation.
-/

namespace Submission.CountableIndexBaire

universe u

/-- A normal subgroup of a Hausdorff Baire topological group is open if it
has a countable compact cover and countably many algebraic cosets. -/
theorem isOpen_of_countable_quotient_of_compact_cover
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [BaireSpace G]
    (H : Subgroup G) [H.Normal] [Countable (G ⧸ H)]
    (K : ℕ → Set G) (hcompact : ∀ n, IsCompact (K n))
    (hsubset : ∀ n, K n ⊆ (H : Set G))
    (hcoverH : (H : Set G) ⊆ ⋃ n, K n) :
    IsOpen (H : Set G) := by
  classical
  let Q := G ⧸ H
  let q : G →* Q := QuotientGroup.mk' H
  have hqsurj : Function.Surjective q := QuotientGroup.mk'_surjective H
  choose representative hrepresentative using hqsurj
  let C : Q × ℕ → Set G := fun i =>
    (fun x : G => representative i.1 * x) '' K i.2
  have hclosed : ∀ i, IsClosed (C i) := by
    intro i
    exact ((hcompact i.2).image (continuous_const_mul (representative i.1))).isClosed
  have hqC (i : Q × ℕ) {z : G} (hz : z ∈ C i) : q z = i.1 := by
    obtain ⟨x, hx, rfl⟩ := hz
    change q (representative i.1 * x) = i.1
    rw [map_mul, hrepresentative]
    have hxone : q x = 1 := (QuotientGroup.eq_one_iff x).2 (hsubset i.2 hx)
    rw [hxone, mul_one]
  have hcover : ⋃ i, C i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    let y : G := (representative (q g))⁻¹ * g
    have hy : y ∈ H := by
      apply (QuotientGroup.eq_one_iff y).1
      change q y = 1
      simp [y, hrepresentative]
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hcoverH hy)
    apply Set.mem_iUnion.2
    refine ⟨(q g, n), y, hn, ?_⟩
    simp [y]
  obtain ⟨i, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  let V : Set G := (fun a : G => z * a) ⁻¹' interior (C i)
  have hVopen : IsOpen V := isOpen_interior.preimage (continuous_const_mul z)
  have h1V : (1 : G) ∈ V := by simpa [V] using hz
  have hVle : V ⊆ (H : Set G) := by
    intro a ha
    have hqz : q z = i.1 := hqC i (interior_subset hz)
    have hqza : q (z * a) = i.1 := hqC i (interior_subset ha)
    have hqa : q a = 1 := by
      rw [map_mul, hqz] at hqza
      exact mul_left_cancel (a := i.1) (by simpa using hqza)
    exact (QuotientGroup.eq_one_iff a).1 hqa
  exact H.isOpen_of_mem_nhds
    (Filter.mem_of_superset (hVopen.mem_nhds h1V) hVle)

end Submission.CountableIndexBaire
