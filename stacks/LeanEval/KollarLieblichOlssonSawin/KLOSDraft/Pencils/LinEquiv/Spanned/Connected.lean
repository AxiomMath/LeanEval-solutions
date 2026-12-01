module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Topology
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Members

set_option maxSynthPendingDepth 3

/-!
# Book 6.5.6 (connectedness lemma), cluster P-lin

Proved from `finite_reducible`, `horizontal_dense`, `pFibre_eq_iUnion`, `exists_isRelClosed`
(P-core black boxes) and the topological gluing lemma `Plin.isConnected_union_diff`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Plin

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- One side of 6.5.6: `(P ∪ {s₁}) \ (Q ∪ {s₂})` is connected. -/
theorem connected_side {𝒟 : Set (Set (CodimOne X))} {B : Set X} (hB : IsTPencilWith 𝒟 B)
    (P Q : Set (CodimOne X)) (hQ : Q.Finite) (s₁ s₂ : CodimOne X)
    (h1 : {s₁} ∈ 𝒟) (h2 : {s₂} ∈ 𝒟) (hne : s₁ ≠ s₂) (hs₁Q : s₁ ∉ Q)
    (hz : ∀ a ∈ P, ∃ z ∈ closure {a.1} ∩ closure {s₁.1}, z ∉ tSupp Q ∧ z ∉ B) :
    IsConnected (tSupp (P ∪ {s₁}) \ (tSupp (P ∪ {s₁}) ∩ tSupp (Q ∪ {s₂}))) := by
  rw [Set.diff_self_inter, tSupp_union, tSupp_union, tSupp_singleton, tSupp_singleton]
  have hT : IsClosed (tSupp Q ∪ closure {s₂.1}) := (isClosed_tSupp hQ).union isClosed_closure
  have hsT : s₁.1 ∉ tSupp Q ∪ closure {s₂.1} := by
    rintro (h | h)
    · exact hs₁Q (mem_of_mem_tSupp h)
    · have := codimOne_eq_of_specializes s₂.2 s₁.2 (specializes_iff_mem_closure.mpr h)
      exact hne (Subtype.ext this).symm
  have hne' : ({s₁} : Set (CodimOne X)) ≠ {s₂} := by simpa using hne
  have hinter := hB.inter_subset _ h1 _ h2 hne'
  rw [tSupp_singleton, tSupp_singleton] at hinter
  refine isConnected_union_diff P (fun a => a.1) s₁.1 _ hT hsT ?_
  intro a ha
  obtain ⟨z, hz1, hzQ, hzB⟩ := hz a ha
  refine ⟨z, hz1, ?_⟩
  rintro (h | h)
  · exact hzQ h
  · exact hzB (hinter ⟨hz1.2, h⟩)

/-- **Book 6.5.6.** -/
theorem cofinite_connected (hX : NPVar X k f) (d : ℕ) (hd1 : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (F : PencilField f) (hF : F.IsPencil f)
    (A₁ A₂ : Set (CodimOne X)) (h₁ : A₁.Finite) (h₂ : A₂.Finite) (hdis : Disjoint A₁ A₂)
    (B : Set X) (hB : IsTPencilWith (pTPencil f F) B)
    (hgp : ∀ y ∈ A₁ ∪ A₂, InGeneralPosition (pTPencil f F) B y.1) :
    ∃ Λ : Set (Set (CodimOne X)), Λ ⊆ pTPencil f F ∧ (pTPencil f F \ Λ).Finite ∧
      ∀ D₁ ∈ Λ, ∀ D₂ ∈ Λ, D₁ ≠ D₂ →
        IsConnected (tSupp (A₁ ∪ D₁) \ (tSupp (A₁ ∪ D₁) ∩ tSupp (A₂ ∪ D₂))) ∧
        IsConnected (tSupp (A₂ ∪ D₂) \ (tSupp (A₁ ∪ D₁) ∩ tSupp (A₂ ∪ D₂))) := by
  obtain ⟨F', -, hF'p, hF'c, hbase, hT⟩ := exists_isRelClosed hX F hF
  have hB' : pBase f F' = B := by rw [hbase]; exact pencilBase_eq_of_isTPencilWith hX F hF B hB
  -- every `y ∈ A₁ ∪ A₂` is horizontal and lies in no member
  have hnomem : ∀ y ∈ A₁ ∪ A₂, ∀ D ∈ pTPencil f F, y ∉ D := fun y hy D hD =>
    not_mem_of_inGeneralPosition (one_le_height_codimOne hX d hd1 hdX y) (hgp y hy) hD
  have hhor : ∀ y ∈ A₁ ∪ A₂, ¬ pVertical f F' y := by
    intro y hy hv
    have hmem : ({y' | pVertical f F' y' ∧ pRing f F' y'.1 = pRing f F' y.1 ∧
        connectedComponentIn (pFibre f F' y \ pBase f F') y'.1 =
          connectedComponentIn (pFibre f F' y \ pBase f F') y.1} : Set (CodimOne X)) ∈
        pTPencil f F' := ⟨y, hv, rfl⟩
    rw [hT] at hmem
    exact hnomem y hy _ hmem ⟨hv, rfl, rfl⟩
  let E : Set (Set (CodimOne X)) := (pTPencil f F' \ Good f F') ∪
    (⋃ y ∈ A₁, {D | D ∈ Good f F' ∧ closure {y.1} ∩ tSupp D ⊆ pBase f F' ∪ tSupp A₂}) ∪
    (⋃ y ∈ A₂, {D | D ∈ Good f F' ∧ closure {y.1} ∩ tSupp D ⊆ pBase f F' ∪ tSupp A₁})
  have hEfin : E.Finite := by
    refine ((finite_not_good hX F' hF'p hF'c).union ?_).union ?_
    · exact h₁.biUnion fun y hy => finite_good_inter_subset hX F' hF'p y
        (hhor y (Or.inl hy)) A₂ h₂ (fun h => Set.disjoint_left.mp hdis hy h)
    · exact h₂.biUnion fun y hy => finite_good_inter_subset hX F' hF'p y
        (hhor y (Or.inr hy)) A₁ h₁ (fun h => Set.disjoint_left.mp hdis h hy)
  rw [← hT]
  refine ⟨pTPencil f F' \ E, Set.diff_subset, ?_, ?_⟩
  · refine hEfin.subset ?_
    intro D hD
    by_contra hDE
    exact hD.2 ⟨hD.1, hDE⟩
  intro D₁ hD₁ D₂ hD₂ hne
  have hD₁E : D₁ ∉ E := hD₁.2
  have hD₂E : D₂ ∉ E := hD₂.2
  have hgood : ∀ D ∈ pTPencil f F' \ E, D ∈ Good f F' := fun D hD => by
    by_contra h; exact hD.2 (Or.inl (Or.inl ⟨hD.1, h⟩))
  obtain ⟨-, s₁, rfl, -⟩ := hgood _ hD₁
  obtain ⟨-, s₂, rfl, -⟩ := hgood _ hD₂
  have hne' : s₁ ≠ s₂ := fun h => hne (by rw [h])
  have hm₁ : ({s₁} : Set (CodimOne X)) ∈ pTPencil f F := by rw [← hT]; exact hD₁.1
  have hm₂ : ({s₂} : Set (CodimOne X)) ∈ pTPencil f F := by rw [← hT]; exact hD₂.1
  have hbad : ∀ (P Q : Set (CodimOne X)) (s : CodimOne X),
      (P = A₁ ∧ Q = A₂ ∨ P = A₂ ∧ Q = A₁) →
      ({s} : Set (CodimOne X)) ∈ pTPencil f F' \ E →
      ∀ a ∈ P, ∃ z ∈ closure {a.1} ∩ closure {s.1}, z ∉ tSupp Q ∧ z ∉ pBase f F' := by
    intro P Q s hPQ hs a ha
    have hgs := hgood _ hs
    by_contra hcon
    push Not at hcon
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine hs.2 (Or.inl (Or.inr ?_))
      refine Set.mem_biUnion ha ⟨hgs, ?_⟩
      rintro z ⟨hz1, hz2⟩
      by_contra hz
      rw [Set.mem_union, not_or] at hz
      rw [tSupp_singleton] at hz2
      exact hz.1 (hcon z ⟨hz1, hz2⟩ hz.2)
    · refine hs.2 (Or.inr ?_)
      refine Set.mem_biUnion ha ⟨hgs, ?_⟩
      rintro z ⟨hz1, hz2⟩
      by_contra hz
      rw [Set.mem_union, not_or] at hz
      rw [tSupp_singleton] at hz2
      exact hz.1 (hcon z ⟨hz1, hz2⟩ hz.2)
  have hnotin : ∀ (s : CodimOne X) (y : CodimOne X), y ∈ A₁ ∪ A₂ →
      ({s} : Set (CodimOne X)) ∈ pTPencil f F → y ≠ s := fun s y hy hm h =>
    hnomem y hy _ hm (by rw [h]; rfl)
  refine ⟨?_, ?_⟩
  · refine connected_side (B := B) (𝒟 := pTPencil f F) hB A₁ A₂ h₂ s₁ s₂ hm₁ hm₂ hne' ?_ ?_
    · intro hs
      exact hnotin s₁ s₁ (Or.inr hs) hm₁ rfl
    · intro a ha
      obtain ⟨z, hz, h3, h4⟩ := hbad A₁ A₂ s₁ (Or.inl ⟨rfl, rfl⟩) hD₁ a ha
      exact ⟨z, hz, h3, hB' ▸ h4⟩
  · rw [Set.inter_comm]
    refine connected_side (B := B) (𝒟 := pTPencil f F) hB A₂ A₁ h₁ s₂ s₁ hm₂ hm₁ hne'.symm ?_ ?_
    · intro hs
      exact hnotin s₂ s₂ (Or.inl hs) hm₂ rfl
    · intro a ha
      obtain ⟨z, hz, h3, h4⟩ := hbad A₂ A₁ s₂ (Or.inr ⟨rfl, rfl⟩) hD₂ a ha
      exact ⟨z, hz, h3, hB' ▸ h4⟩

end KLOS.Plin

end
