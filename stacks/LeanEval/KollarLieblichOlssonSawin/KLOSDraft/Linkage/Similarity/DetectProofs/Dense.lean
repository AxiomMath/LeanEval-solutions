module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Generic

set_option maxSynthPendingDepth 3

/-!
# Zariski-dense sets of sections (helper for `Detect`)

`IsGeneric` (Defs) is "contains a nonempty Zariski-open". Book 8.5.12 only produces a *dense
subset* (its source, Néron's theorem 8.4.5, gives merely an infinite set of pencil parameters),
so we need the weaker predicate `IsZDense`: for every choice of finite bases, every nonzero
polynomial in the coordinates has a non-vanishing point in the set.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {ι : Type} [Finite ι]

/-- `S` is Zariski dense in `∏ Γ(Mᵢ, ⊤)` (for every finite-dimensional presentation by bases, `S`
is not contained in the zero set of a nonzero polynomial). -/
def IsZDense (f : X ⟶ Spec (.of k)) (M : ι → X.Modules) (S : Set (∀ i, Γ(M i, ⊤))) : Prop :=
  ∀ (n : ι → ℕ) (b : ∀ i, letI := kModule f (M i); Module.Basis (Fin (n i)) k Γ(M i, ⊤))
    (P : MvPolynomial (Σ i, Fin (n i)) k), P ≠ 0 →
    ∃ s ∈ S, MvPolynomial.eval (fun ij : Σ i, Fin (n i) =>
        letI := kModule f (M ij.1); (b ij.1).repr (s ij.1) ij.2) P ≠ 0

theorem IsZDense.mono {M : ι → X.Modules} {S T : Set (∀ i, Γ(M i, ⊤))} (h : IsZDense f M S)
    (hST : S ⊆ T) : IsZDense f M T := fun n b P hP => by
  obtain ⟨s, hs, h⟩ := h n b P hP
  exact ⟨s, hST hs, h⟩

/-- A generic set meets every Zariski-dense set. -/
theorem IsGeneric.inter_zdense_nonempty {M : ι → X.Modules} {S T : Set (∀ i, Γ(M i, ⊤))}
    (hS : IsGeneric f M S) (hT : IsZDense f M T) : (S ∩ T).Nonempty := by
  obtain ⟨n, b, P, hP, hS⟩ := hS
  obtain ⟨s, hs, h⟩ := hT n b P hP
  exact ⟨s, hS s h, hs⟩

/-- The intersection of a generic set and a dense set is dense (change of basis). -/
theorem IsGeneric.inter_zdense {M : ι → X.Modules} {S T : Set (∀ i, Γ(M i, ⊤))}
    (hS : IsGeneric f M S) (hT : IsZDense f M T) : IsZDense f M (S ∩ T) := by
  classical
  intro n b P hP
  obtain ⟨n0, b0, P0, hP0, hSP⟩ := hS
  haveI : Fintype ι := Fintype.ofFinite ι
  letI : ∀ i, Module k Γ(M i, ⊤) := fun i => kModule f (M i)
  obtain ⟨Q, hQ, hQe⟩ := exists_poly_of_basis (Pi.basis b) (Pi.basis b0) P0 hP0
  obtain ⟨s, hsT, hs⟩ := hT n b (P * Q) (mul_ne_zero hP hQ)
  rw [map_mul] at hs
  have h1 : MvPolynomial.eval ((Pi.basis b).repr s) Q ≠ 0 := right_ne_zero_of_mul hs
  have h2 : MvPolynomial.eval ((Pi.basis b).repr s) P ≠ 0 := left_ne_zero_of_mul hs
  rw [hQe] at h1
  refine ⟨s, ⟨hSP s ?_, hsT⟩, ?_⟩
  · exact h1
  · exact h2

end KLOS.Lsim

end
