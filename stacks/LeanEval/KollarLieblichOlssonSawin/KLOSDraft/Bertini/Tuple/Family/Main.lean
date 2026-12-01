module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Family.Dict
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.PolyFn
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Tuple.Family.Spread

set_option maxSynthPendingDepth 3

/-!
# Spreading out for tuples (`isGeneral_tuple_of_dense`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace KLOS.Bertini.Tuple.Family

open KLOS.Lsim.Avoid KLOS.Bertini Stacks.Ample Stacks.Chow

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (L : X.Modules) [IsInvertibleModule X L] (V : LinSys f L) [FiniteDimensional k V] (c : ℕ)

/-- The coordinate basis of the tuple space indexed by the parameter index set. -/
def tupleBasis : Module.Basis (Idx f (Lc L c) (Vc f L V c)) k (Fin c → V) :=
  (Pi.basis fun _ : Fin c => Module.finBasis k V).reindex
    (Equiv.sigmaCongrRight fun _ => Equiv.ulift.symm)

theorem tupleBasis_repr (s : Fin c → V) (j : Idx f (Lc L c) (Vc f L V c)) :
    (tupleBasis f L V c).repr s j = tupleCoords f (Lc L c) (Vc f L V c) s j := by
  obtain ⟨i, ⟨t⟩⟩ := j
  simp [tupleBasis, tupleCoords, coords, Pi.basis_repr]
  rfl


theorem tupleBasis_repr_fun (s : Fin c → V) :
    ⇑((tupleBasis f L V c).repr s) = tupleCoords f (Lc L c) (Vc f L V c) s :=
  funext (tupleBasis_repr f L V c s)

theorem tupleCoords_surjective (a : Idx f (Lc L c) (Vc f L V c) → k) :
    ∃ s : Fin c → V, tupleCoords f (Lc L c) (Vc f L V c) s = a := by
  refine ⟨(tupleBasis f L V c).repr.symm (Finsupp.equivFunOnFinite.symm a), ?_⟩
  funext j
  rw [← tupleBasis_repr]
  simp

/-- **Spreading out for tuples** (tuple version of `isGeneral_irreducible_of_dense`). -/
theorem isGeneral_tuple_of_dense' [Infinite k] [IsProper f] (d : ℕ)
    (hdense : ∀ φ : (Fin c → V) → k, IsPolyFn φ → (∃ s, φ s ≠ 0) →
      ∃ s : Fin c → V, φ s ≠ 0 ∧ GI f (tupleIdeal L (fun i => sec (s i))) ∧
        topologicalKrullDim (⋂ i, zeroLocus L (sec (s i)) : Set X) ≤ (d : WithBot ℕ∞)) :
    IsGeneral (k := k) (V := Fin c → V) (fun s =>
      GI f (tupleIdeal L (fun i => sec (s i))) ∧
        topologicalKrullDim (⋂ i, zeroLocus L (sec (s i)) : Set X) ≤ (d : WithBot ℕ∞)) := by
  classical
  have hfp := finitePresentation_univMap f L V c
  -- the dictionary for a tuple
  have dict : ∀ (s : Fin c → V) (p : Spec (.of k)),
      (GeometricallyIrreducible ((univMap f L V c).fiberToSpecResidueField
          (ratPoint (tupleCoords f (Lc L c) (Vc f L V c) s) p)) ∧
        (univMap f L V c).fiberDimension (ratPoint (tupleCoords f (Lc L c) (Vc f L V c) s) p) ≤
          (d : WithBot ℕ∞)) ↔
      (GI f (tupleIdeal L (fun i => sec (s i))) ∧
        topologicalKrullDim (⋂ i, zeroLocus L (sec (s i)) : Set X) ≤ (d : WithBot ℕ∞)) := by
    intro s p
    have e : ratPoint (tupleCoords f (Lc L c) (Vc f L V c) s) p =
        tuplePoint f (Lc L c) (Vc f L V c) s p := rfl
    rw [e, geometricallyIrreducible_fiber_iff, fiberDimension_univMap,
      Tuple.support_tupleIdeal]
  have hex : ∀ P : MvPolynomial (Idx f (Lc L c) (Vc f L V c)) k, P ≠ 0 →
      ∃ a, MvPolynomial.eval a P ≠ 0 := by
    intro P hP
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun a => by simpa using h a)
  obtain ⟨F, hF0, hF⟩ := Spread.exists_poly_of_dense (univMap f L V c) hfp d (by
    intro P hP
    obtain ⟨a0, ha0⟩ := hex P hP
    obtain ⟨s0, hs0⟩ := tupleCoords_surjective f L V c a0
    have hpoly : IsPolyFn (k := k) (fun s : Fin c → V =>
        MvPolynomial.eval (tupleCoords f (Lc L c) (Vc f L V c) s) P) := by
      obtain ⟨G, -, hG⟩ := exists_poly_of_basis (Module.finBasis k (Fin c → V))
        (tupleBasis f L V c) P hP
      refine ⟨G, fun s => ?_⟩
      have := hG s
      rw [tupleBasis_repr_fun] at this
      exact this.symm
    obtain ⟨s, hs, hgood⟩ := hdense _ hpoly ⟨s0, by simpa [hs0] using ha0⟩
    exact ⟨tupleCoords f (Lc L c) (Vc f L V c) s, hs, fun p => (dict s p).2 hgood⟩)
  obtain ⟨G, hG0, hG⟩ := exists_poly_of_basis (Module.finBasis k (Fin c → V))
    (tupleBasis f L V c) F hF0
  refine ⟨G, hG0, fun s hs => ?_⟩
  obtain ⟨p⟩ : Nonempty (Spec (.of k)) := ⟨⟨⊥, inferInstance⟩⟩
  refine (dict s p).1 (hF _ ?_ p)
  have := hG s
  rw [tupleBasis_repr_fun] at this
  rw [← this]
  exact hs

end KLOS.Bertini.Tuple.Family

end
