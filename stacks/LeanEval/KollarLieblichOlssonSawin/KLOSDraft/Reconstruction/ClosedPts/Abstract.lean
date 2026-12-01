module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPts.Zariski

set_option maxSynthPendingDepth 3

/-!
# Closed points as intersections of good members (KLOS N4.2.4, abstract form)

Let `V` be a finite-dimensional vector space over an infinite field (the sections of `𝒪(m)`
vanishing at `z`), and `S f ⊆ X` the support of the member `f`. Suppose

* each `S f` (`f ≠ 0`) is closed and contains `z`;
* `V` separates `z` from every other point `x`: the `f` vanishing at `x` lie in a proper subspace
  (Stacks 0FD5, for `m ≫ 0`);
* the *good* members contain a nonempty Zariski-open subset of `V` (Bertini, KLOS EF-13).

On a noetherian space `X`, `{z}` is then the intersection of the supports of finitely many good
members. The proof is a noetherian induction: a closed `B ∋ z` with `B ≠ {z}` is cut strictly smaller
by a good member avoiding the proper subspace attached to a point of `B ∖ {z}`.
-/

@[expose] public noncomputable section

open TopologicalSpace

namespace KLOS

variable {κ V X : Type*} [Field κ] [Infinite κ] [AddCommGroup V] [Module κ V] [FiniteDimensional κ V]
  [TopologicalSpace X] [NoetherianSpace X]

theorem exists_finset_inter_eq_singleton (S : V → Set X) (z : X) (good : V → Prop)
    (hclosed : ∀ f, f ≠ 0 → IsClosed (S f)) (hz : ∀ f, f ≠ 0 → z ∈ S f)
    (hsep : ∀ x : X, x ≠ z → ∃ T : Submodule κ V, T ≠ ⊤ ∧ ∀ f, f ≠ 0 → x ∈ S f → f ∈ T)
    (hgood0 : ∀ f, good f → f ≠ 0)
    (hopen : ∃ O : Set V, IsZariskiOpen (k := κ) O ∧ O.Nonempty ∧ ∀ f ∈ O, good f) :
    ∃ s : Finset V, (∀ f ∈ s, good f) ∧ (⋂ f ∈ s, S f) = {z} := by
  classical
  obtain ⟨O, hO, hOne, hOgood⟩ := hopen
  have key : ∀ B : Closeds X, ∃ s : Finset V, (∀ f ∈ s, good f) ∧
      (B : Set X) ∩ (⋂ f ∈ s, S f) ⊆ {z} := by
    intro B
    induction B using WellFoundedLT.induction with
    | _ B ih =>
      by_cases hB : (B : Set X) ⊆ {z}
      · exact ⟨∅, by simp, by simpa using hB⟩
      · obtain ⟨x, hxB, hxz⟩ := Set.not_subset.mp hB
        obtain ⟨T, hT, hTx⟩ := hsep x hxz
        obtain ⟨f, hfO, hfT⟩ := exists_mem_not_mem_of_isZariskiOpen hO hOne hT
        have hfgood := hOgood f hfO
        have hf0 := hgood0 f hfgood
        have hxf : x ∉ S f := fun h => hfT (hTx f hf0 h)
        let B' : Closeds X := ⟨(B : Set X) ∩ S f, B.isClosed.inter (hclosed f hf0)⟩
        have hlt : B' < B := by
          refine lt_of_le_of_ne (fun y hy => hy.1) fun h => hxf ?_
          have : x ∈ (B' : Set X) := by rw [h]; exact hxB
          exact this.2
        obtain ⟨s, hsgood, hs⟩ := ih B' hlt
        refine ⟨insert f s, ?_, ?_⟩
        · intro g hg
          rcases Finset.mem_insert.mp hg with rfl | hg
          · exact hfgood
          · exact hsgood g hg
        · intro y ⟨hyB, hy⟩
          simp only [Finset.mem_insert, Set.mem_iInter, forall_eq_or_imp] at hy
          exact hs ⟨⟨hyB, hy.1⟩, by simpa using hy.2⟩
  obtain ⟨s, hsgood, hs⟩ := key ⊤
  refine ⟨s, hsgood, Set.Subset.antisymm (by simpa using hs) ?_⟩
  rintro y rfl
  simp only [Set.mem_iInter]
  exact fun f hf => hz f (hgood0 f (hsgood f hf))

end KLOS

end
