module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# D1 node CAS, helper: algebraically independent generators

Chooses, for a finite subset `S` of a characteristic-`0` field, an algebraically independent subset over which every element of `S` is algebraic (`exists_alg_indep_basis`), and turns algebraicity into a polynomial relation (`exists_mvPolynomial_relation`). Part of the Cassels embedding theorem replacing Noether normalisation (BMRS Lemma 4.2).
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Polynomial

/-- A finite subset `S` of a characteristic-`0` field contains a subset `u` algebraically independent over `ℤ` such that every element of `S` is algebraic over `ℤ[u]`. -/
theorem exists_alg_indep_basis (E : Type) [Field E] [CharZero E] (S : Finset E) :
    ∃ (u : Set E), u ⊆ S ∧ AlgebraicIndependent ℤ ((↑) : u → E) ∧
      ∀ x ∈ S, IsAlgebraic (Algebra.adjoin ℤ (Set.range ((↑) : u → E))) x := by
  classical
  have h0 : AlgebraicIndepOn ℤ id (∅ : Set E) := by
    exact algebraicIndependent_empty_type_iff.2 (RingHom.injective_int (algebraMap ℤ E))
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℤ) ∅ (S : Set E)
    (Set.empty_subset _) h0
  refine ⟨u, hu.prop.2, hu.prop.1, fun x hx => ?_⟩
  rw [Subtype.range_coe]
  by_cases hxu : x ∈ u
  · exact isAlgebraic_algebraMap (⟨x, Algebra.subset_adjoin hxu⟩ : Algebra.adjoin ℤ u)
  · by_contra hnot
    have htr : Transcendental (Algebra.adjoin ℤ (id '' u)) x := by
      rw [Set.image_id]; exact hnot
    have := hu.prop.1.insert (i := x) htr
    have hle := hu.2 (y := insert x u) ⟨this, Set.insert_subset hx hu.prop.2⟩ (Set.subset_insert _ _)
    exact hxu (hle (Set.mem_insert _ _))

/-- An element algebraic over `ℤ[t]` (`t` algebraically independent) is a root of a nonzero polynomial over `MvPolynomial ι ℤ` evaluated through `aeval t`. -/
theorem exists_mvPolynomial_relation (E : Type) [Field E] {ι : Type} (t : ι → E)
    (ht : AlgebraicIndependent ℤ t) (x : E)
    (hx : IsAlgebraic (Algebra.adjoin ℤ (Set.range t)) x) :
    ∃ g : (MvPolynomial ι ℤ)[X], g ≠ 0 ∧
      g.eval₂ (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] E).toRingHom x = 0 := by
  obtain ⟨g0, hg0, hg0x⟩ := hx
  let e := ht.aevalEquiv
  have he : ∀ a, (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] E) (e.symm a) = (a : E) := by
    intro a
    have h1 := congrArg Subtype.val (e.apply_symm_apply a)
    have h2 : ((e (e.symm a) : Algebra.adjoin ℤ (Set.range t)) : E) =
        (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] E) (e.symm a) := rfl
    rw [← h2]; exact h1
  refine ⟨g0.map (e.symm : _ →+* _), ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff e.symm.injective).2 hg0
  · rw [Polynomial.eval₂_map]
    have : (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] E).toRingHom.comp (e.symm : _ →+* _) =
        algebraMap (Algebra.adjoin ℤ (Set.range t)) E := by
      ext a; exact he a
    rw [this]
    simpa [Polynomial.aeval_def] using hg0x

end AbsoluteProfiniteRigidity.Submission.D1
