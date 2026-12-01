module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Defs
public import LeanEval.AbsoluteProfiniteRigidity.D1.Cassels.Assembly
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# D1 node CAS: a Cassels-type embedding theorem (replaces Noether normalisation, BMRS Lemma 4.2)

A finitely generated subring of a field of characteristic `0` embeds into `ℤ_[p]` for some prime
`p ≡ 1 (mod 3)`. Route: adjoin a primitive cube root of unity; choose a transcendence basis and a
primitive element `r` with minimal polynomial `f(t, T)`; specialise `t` to integers keeping the
discriminant and denominators nonzero; pick a prime `p ≡ 1 mod 3` (Dirichlet, or Schur-type
argument) where the specialised polynomial (and `X² + X + 1`) has a simple root mod `p`; lift by
Hensel; perturb the integer specialisation `p`-adically to algebraically independent `p`-adic
integers (`ℤ_[p]` is uncountable) and lift the root again by Hensel.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Polynomial

/-- Main Cassels-type theorem: a finitely generated subring of a characteristic-`0` field embeds into `ℤ_[p]` for some prime `p ≡ 1 (mod 3)`. -/
theorem exists_padic_embedding (k : Type) [Field k] [CharZero k] (s : Finset k) :
    ∃ (p : ℕ) (_ : Fact p.Prime), p % 3 = 1 ∧
      ∃ θ : Subring.closure (s : Set k) →+* ℤ_[p], Function.Injective θ := by
  classical
  set E := AlgebraicClosure k
  have hm : (Polynomial.X ^ 2 + Polynomial.X + 1 : E[X]).Monic := by monicity!
  have hd : (Polynomial.X ^ 2 + Polynomial.X + 1 : E[X]).natDegree = 2 := by compute_degree!
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (k := E)
    (Polynomial.X ^ 2 + Polynomial.X + 1 : E[X]) (by
      rw [Polynomial.degree_eq_natDegree hm.ne_zero, hd]; norm_num)
  have hw' : w ^ 2 + w + 1 = 0 := by simpa using hw
  set S : Finset E := s.image (algebraMap k E) ∪ {w} with hS
  have hwS : w ∈ S := by simp [hS]
  obtain ⟨p, hp, hp3, θ', hθ'⟩ := exists_padic_embedding_aux E S w hwS hw'
  have hsub : Subring.closure (s : Set k) ≤ (Subring.closure (S : Set E)).comap (algebraMap k E) := by
    refine Subring.closure_le.2 (fun x hx => ?_)
    exact Subring.subset_closure (by simp only [hS, Finset.coe_union, Finset.coe_image, Finset.coe_singleton]; exact Or.inl ⟨x, hx, rfl⟩)
  let g : Subring.closure (s : Set k) →+* Subring.closure (S : Set E) :=
    ((algebraMap k E).comp (Subring.closure (s : Set k)).subtype).codRestrict _ (fun x => hsub x.2)
  have hg : Function.Injective g := by
    intro x y hxy
    have : algebraMap k E x = algebraMap k E y := congrArg Subtype.val hxy
    exact Subtype.ext ((algebraMap k E).injective this)
  exact ⟨p, hp, hp3, θ'.comp g, hθ'.comp hg⟩

end AbsoluteProfiniteRigidity.Submission.D1
