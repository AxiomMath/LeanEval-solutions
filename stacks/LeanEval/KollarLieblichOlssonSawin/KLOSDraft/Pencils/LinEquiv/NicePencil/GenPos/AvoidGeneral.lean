module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Family.Main
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.Incidence

set_option maxSynthPendingDepth 3

/-!
# Generic pairs avoid a closed set once one pair does

For a proper `k`-scheme `X`, a finite-dimensional linear system `V ⊆ Γ(X, L)` and a closed
`Z ⊆ X`: if some pair `(s₀, s₁) ∈ V²` has `Z ∩ Z(s₀) ∩ Z(s₁) = ∅`, then this holds for a general
pair (the image of the incidence under the proper projection is closed, so its complement is a
nonempty open set).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample

universe u

namespace KLOS.NicePencil.GenPos

open KLOS.Lsim.Avoid KLOS.Bertini KLOS.Bertini.Tuple.Family

theorem isGeneral_pair_disjoint {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] (L : X.Modules) [IsInvertibleModule X L] (V : LinSys f L)
    [FiniteDimensional k V] (Z : Set X) (hZ : IsClosed Z)
    (hgood : ∃ s : Fin 2 → V, Disjoint (⋂ i, locus (s i)) Z) :
    IsGeneral (k := k) (V := Fin 2 → V) (fun s => Disjoint (⋂ i, locus (s i)) Z) := by
  classical
  obtain ⟨U, hU⟩ := exists_isOpen_avoid f (Lc L 2) (Vc f L V 2) Z hZ
  obtain ⟨s0, hs0⟩ := hgood
  obtain ⟨p⟩ : Nonempty (Spec (.of k)) := ⟨⟨⊥, inferInstance⟩⟩
  have hne : U.1.Nonempty := ⟨tuplePoint f (Lc L 2) (Vc f L V 2) s0 p, (hU s0 p).2 hs0⟩
  obtain ⟨P, hP0, hP⟩ := exists_poly_of_isOpen U hne
  obtain ⟨G, hG0, hG⟩ := exists_poly_of_basis (Module.finBasis k (Fin 2 → V))
    (tupleBasis f L V 2) P hP0
  refine ⟨G, hG0, fun s hs => ?_⟩
  have h := hG s
  rw [tupleBasis_repr_fun] at h
  have h1 : tuplePoint f (Lc L 2) (Vc f L V 2) s p ∈ U :=
    hP (tupleCoords f (Lc L 2) (Vc f L V 2) s) (by rw [← h]; exact hs) p
  exact (hU s p).1 h1

end KLOS.NicePencil.GenPos

end
