module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.NonCartierProof.Open

set_option maxSynthPendingDepth 3

/-!
# Non-(ℚ-)Cartier centres and their use in 6.4.8

The finiteness of non-(ℚ-)Cartier centres (book 10.3.19–10.3.21, [BGS11, 6.7]) is not formalised:
the route through it (`exists_open_cartier_along`, needing Néron–Severi finite generation and the
partial Albanese) was deleted as off the critical path.

* `isQCartier_of_nonQCartierLocus_subset`: the consequence used in 6.4.8 (E9 in the book notes):
  a Weil divisor whose non-`ℚ`-Cartier locus lies in a closed `B` that contains no closure of a
  non-`ℚ`-Cartier centre is `ℚ`-Cartier. (Does not use the finiteness.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The Cartier locus of a finitely supported Weil divisor is open: a local equation `f` of `D`
at `x` has `div f - D` finitely supported, and the components in its support not passing through
`x` can be removed from a neighbourhood. -/
theorem isOpen_cartierLocus {D : Div X} (hD : D.IsFin) : IsOpen {x | IsCartierAt D x} :=
  isOpen_cartierLocus' hD

/-- The `ℚ`-Cartier locus of a finitely supported Weil divisor is open. -/
theorem isOpen_qCartierLocus {D : Div X} (hD : D.IsFin) :
    IsOpen {x | ∃ m : ℕ, 0 < m ∧ IsCartierAt (m • D) x} :=
  isOpen_qCartierLocus' hD

/-- A finitely supported divisor which is `ℚ`-Cartier at every point of a quasi-compact `X` is
`ℚ`-Cartier (with a uniform multiple). -/
theorem isQCartier_of_forall [CompactSpace X] {D : Div X} (hD : D.IsFin)
    (h : ∀ x : X, ∃ m : ℕ, 0 < m ∧ IsCartierAt (m • D) x) : IsQCartier D :=
  isQCartier_of_forall' hD h

/-- A nonempty closed subset of a scheme has the generic point of an irreducible component. -/
theorem exists_isGenericPointOfComponent {S : Set X} (hS : IsClosed S)
    (hne : S.Nonempty) : ∃ x, IsGenericPointOfComponent S x := by
  obtain ⟨x₀, hx₀⟩ := hne
  haveI : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
  set x₁ : S := ⟨x₀, hx₀⟩ with hx₁
  have hmax : Maximal IsIrreducible (irreducibleComponent x₁) :=
    irreducibleComponent_mem_irreducibleComponents x₁
  have hirr : IsIrreducible (irreducibleComponent x₁) := isIrreducible_irreducibleComponent
  have hgen : closure {hirr.genericPoint} = irreducibleComponent x₁ := by
    have := hirr.isGenericPoint_genericPoint_closure
    rw [(isClosed_irreducibleComponent (x := x₁)).closure_eq] at this
    exact this.def
  refine ⟨hirr.genericPoint.1, hirr.genericPoint.2, fun y hy hyg => ?_⟩
  have hyg' : (⟨y, hy⟩ : S) ⤳ hirr.genericPoint := Topology.IsInducing.subtypeVal.specializes_iff.1 hyg
  have h1 : irreducibleComponent x₁ ≤ closure {(⟨y, hy⟩ : S)} := by
    rw [← hgen]
    exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hyg')) isClosed_closure
  have h2 := hmax.eq_of_le (isIrreducible_singleton.closure) h1
  have h3 : (⟨y, hy⟩ : S) ∈ closure {hirr.genericPoint} := by
    rw [hgen, h2]; exact subset_closure rfl
  exact Topology.IsInducing.subtypeVal.specializes_iff.2 (specializes_iff_mem_closure.2 h3)

variable [IsNoetherian X]

/-- **Consequence of 10.3.19 used in 6.4.8.** If the non-`ℚ`-Cartier locus of a finitely
supported divisor `D` lies in a closed `B` and no non-`ℚ`-Cartier centre has its closure inside
`B`, then `D` is `ℚ`-Cartier. -/
theorem isQCartier_of_nonQCartierLocus_subset {D : Div X} (hD : D.IsFin) {B : Set X}
    (hsub : nonQCartierLocus D ⊆ B)
    (hcentre : ∀ x, IsNonQCartierCentre x → ¬ closure {x} ⊆ B) : IsQCartier D := by
  refine isQCartier_of_forall hD fun x => ?_
  by_contra hx
  push Not at hx
  have hmem : x ∈ nonQCartierLocus D := fun m hm hc => hx m hm hc
  have hclosed : IsClosed (nonQCartierLocus D) := by
    have := (isOpen_qCartierLocus hD).isClosed_compl
    convert this using 1
    ext y
    simp [nonQCartierLocus]
  obtain ⟨z, hz⟩ := exists_isGenericPointOfComponent hclosed ⟨x, hmem⟩
  exact hcentre z ⟨D, hD, hz⟩
    ((closure_minimal (Set.singleton_subset_iff.2 hz.1) hclosed).trans hsub)

end KLOS

end
