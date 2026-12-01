module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.ChangeOfBasis
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.DivSet

set_option maxSynthPendingDepth 3

/-!
# Generic sets of sections: elementary lemmas (cluster L-sim)

`IsGeneric` (Defs) is the formalization of "dense open subset of the `k`-points of a product of
linear systems". Nodes in this file:

* `IsGeneric.mono`, `IsGeneric.nonempty`, `IsGeneric.inter` (change of basis: the product of the
  two polynomials after rewriting the second one in the coordinates of the first basis);
* `isDivSet_zeroSetOf`: the zero set of a nonzero section of an invertible sheaf on an integral
  noetherian scheme is a finite union of closures of codimension-one points (Krull's
  Hauptidealsatz).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS

section

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {ι : Type} [Finite ι]
  {M : ι → X.Modules}

theorem IsGeneric.mono {S T : Set (∀ i, Γ(M i, ⊤))} (h : IsGeneric f M S) (hST : S ⊆ T) :
    IsGeneric f M T := by
  obtain ⟨n, b, P, hP, hS⟩ := h
  exact ⟨n, b, P, hP, fun s hs => hST (hS s hs)⟩

/-- Over an infinite field a generic set is nonempty. -/
theorem IsGeneric.nonempty [Infinite k] {S : Set (∀ i, Γ(M i, ⊤))} (h : IsGeneric f M S) :
    S.Nonempty := by
  obtain ⟨n, b, P, hP, hS⟩ := h
  obtain ⟨x, hx⟩ : ∃ x : (Σ i, Fin (n i)) → k, MvPolynomial.eval x P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hP (MvPolynomial.funext fun x => by simpa using hcon x)
  let s : ∀ i, Γ(M i, ⊤) := fun i =>
    letI := kModule f (M i); (b i).repr.symm (Finsupp.equivFunOnFinite.symm fun j => x ⟨i, j⟩)
  refine ⟨s, hS s ?_⟩
  have hxs : (fun ij : Σ i, Fin (n i) =>
      letI := kModule f (M ij.1); (b ij.1).repr (s ij.1) ij.2) = x := by
    funext ij
    simp [s]
  rw [hxs]
  exact hx

/-- The intersection of two generic sets is generic (the product of the two polynomials, after a
change of basis). -/
theorem IsGeneric.inter {S T : Set (∀ i, Γ(M i, ⊤))} (hS : IsGeneric f M S)
    (hT : IsGeneric f M T) : IsGeneric f M (S ∩ T) := by
  classical
  haveI := Fintype.ofFinite ι
  obtain ⟨n, b, P, hP, hS⟩ := hS
  obtain ⟨n', b', P', hP', hT⟩ := hT
  letI : ∀ i, Module k Γ(M i, ⊤) := fun i => kModule f (M i)
  obtain ⟨Q, hQ, hQe⟩ := Lsim.exists_poly_of_basis (Pi.basis b) (Pi.basis b') P' hP'
  refine ⟨n, b, P * Q, mul_ne_zero hP hQ, fun s hs => ?_⟩
  have hfun : (fun ij : Σ i, Fin (n i) => (b ij.1).repr (s ij.1) ij.2) = ⇑((Pi.basis b).repr s) := by
    funext ij; rw [Pi.basis_repr]
  rw [hfun, map_mul] at hs
  have h1 : MvPolynomial.eval (⇑((Pi.basis b).repr s)) P ≠ 0 := left_ne_zero_of_mul hs
  have h2 := right_ne_zero_of_mul hs
  rw [hQe] at h2
  have hfun' : (fun ij : Σ i, Fin (n' i) => (b' ij.1).repr (s ij.1) ij.2) =
      ⇑((Pi.basis b').repr s) := by
    funext ij; rw [Pi.basis_repr]
  exact ⟨hS s (by rw [hfun]; exact h1), hT s (by rw [hfun']; exact h2)⟩

end

section

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]

/-- The zero set of a nonzero global section of a line bundle on an integral noetherian scheme is
a (reduced) divisor in the sense of `IsDivSet` (`X` quasi-compact: otherwise false, e.g. infinitely many copies of `𝔸¹` glued along `𝔸¹∖0`): it is the union of the closures of finitely many
codimension-one points. (`s ≠ 0` is expressed by `zeroSetOf s ≠ univ`.) -/
theorem isDivSet_zeroSetOf (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (s : Γ(L, ⊤))
    (hs : zeroSetOf L s ≠ Set.univ) : IsDivSet X (zeroSetOf L s) :=
  Lsim.isDivSet_zeroSetOf L s hs

end

end KLOS

end
