module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.Noether
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.GaloisFactor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.Setup
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.Final

set_option maxSynthPendingDepth 3

/-!
# Core: constant specializations of an irreducible polynomial over `K(T)[t]`

Let `K` be a Hilbertian field of characteristic `0`, `g ∈ K[T][t][X]` monic with image in
`K(T)[t][X]` irreducible. Then `g(c) ∈ K[t][X]` (specialize `T := c`) is irreducible for infinitely
many `c ∈ K`.

Plan: factor `g` over `Ω = \bar{K(T)}` (`exists_galois_factorization`: factors `Γ` defined over a
finite Galois `N/K(T)`, permuted transitively); build the ring `R ⊂ N` (`exists_setup`) with
primitive-element polynomial `p0`; `K` Hilbertian gives infinitely many `c` with `p0(c)` irreducible;
for such `c` (outside finitely many) the specializations `R → K̄` over `T ↦ c` form one
`Gal(K̄/K)`-orbit, the specialized factors are absolutely irreducible (`exists_spec_irreducible`)
and the conclusion follows from `irreducible_of_transitive`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

theorem core (K : Type*) [Field K] [CharZero K] (hK : KLOS.IsHilbertian K)
    (g : (Polynomial (Polynomial K))[X]) (hm : g.Monic)
    (hirr : Irreducible (g.map (Polynomial.mapRingHom
      (algebraMap (Polynomial K) (RatFunc K))))) :
    {c : K | Irreducible (g.map (Polynomial.mapRingHom (Polynomial.evalRingHom c)))}.Infinite := by
  classical
  have hGm : (g.map (Polynomial.mapRingHom (algebraMap (Polynomial K) (RatFunc K)))).Monic :=
    hm.map _
  obtain ⟨N, hfd, hgal, Γ, hΓm, hΓprod, hΓirr, hΓtrans⟩ :=
    exists_galois_factorization (RatFunc K) _ hGm hirr
  have hprod : g.map (Polynomial.mapRingHom
      ((algebraMap (RatFunc K) N).comp (algebraMap (Polynomial K) (RatFunc K)))) = ∏ g ∈ Γ, g := by
    rw [← hΓprod, Polynomial.map_map, ← Polynomial.mapRingHom_comp]
  have hΓne : Γ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.prod_empty] at hΓprod
    have h1 : (g.map (Polynomial.mapRingHom (algebraMap (Polynomial K) (RatFunc K)))) = 1 := by
      apply Polynomial.map_injective (Polynomial.mapRingHom (algebraMap (RatFunc K) N))
        (Polynomial.map_injective _ (algebraMap (RatFunc K) N).injective)
      simpa using hΓprod
    exact hirr.not_isUnit (by rw [h1]; exact isUnit_one)
  obtain ⟨s, p0, R, _, _, _, Γ', hs, hΓ'ne, hp0m, hp0d, hp0irr, hΓ'm, hΓ'prod, ⟨ι, hιinj, hιirr⟩,
    hΓ'trans, hnz, hspec⟩ :=
    exists_setup K g N (AlgebraicClosure (RatFunc K)) Γ hΓne hΓm hprod hΓirr hΓtrans
  have hp0irrA : Irreducible p0 := (hp0m.irreducible_iff_irreducible_map_fraction_map).2 hp0irr
  have hsep : (p0.map (algebraMap (Polynomial K) (RatFunc K))).Separable := hp0irr.separable
  have hH := hK p0 hp0irrA hp0d hsep
  letI : Algebra R (AlgebraicClosure (RatFunc K)) := ι.toAlgebra
  have hN : ∀ g' ∈ Γ', ∃ sg : R, sg ≠ 0 ∧ ∀ φ : R →+* AlgebraicClosure K, φ sg ≠ 0 →
      Irreducible (g'.map (Polynomial.mapRingHom φ)) := by
    intro g' hg'
    obtain ⟨sg, h0, h⟩ := exists_spec_irreducible (R := R) (Ω := AlgebraicClosure (RatFunc K))
      hιinj g' (hΓ'm g' hg') (hιirr g' hg')
    exact ⟨sg, h0, fun φ hφ => h (AlgebraicClosure K) φ hφ⟩
  choose! sN hsN0 hsN using hN
  have hrN : ∏ g' ∈ Γ', sN g' ≠ 0 := Finset.prod_ne_zero_iff.2 fun g' hg' => hsN0 g' hg'
  obtain ⟨a, ha0, ha⟩ := hnz _ hrN
  obtain ⟨a', ha'0, ha'⟩ := exists_squarefree_spec K g hm hirr
  have hbad : {c : K | (s * a * a').eval c = 0}.Finite := by
    have h0 : s * a * a' ≠ 0 := mul_ne_zero (mul_ne_zero hs ha0) ha'0
    exact Polynomial.finite_setOf_isRoot h0
  refine (hH.diff hbad).mono ?_
  rintro c ⟨hcH, hcbad⟩
  simp only [Set.mem_setOf_eq, Polynomial.eval_mul, mul_eq_zero, not_or] at hcbad
  obtain ⟨⟨hcs, hca⟩, hca'⟩ := hcbad
  obtain ⟨⟨ψ0, hψ0⟩, hconjAll⟩ := hspec c hcs hcH
  have hψrN : ψ0 (∏ g' ∈ Γ', sN g') ≠ 0 := ha c hca ψ0 hψ0
  rw [map_prod, Finset.prod_ne_zero_iff] at hψrN
  refine irreducible_of_transitive K g hm c Γ' hΓ'ne hΓ'prod ψ0 hψ0 ?_ hΓ'trans ?_ (ha' c hca')
  · intro g' hg'
    exact hsN g' hg' ψ0 (hψrN g' hg')
  · intro σ
    refine hconjAll ψ0 (ψ0.comp (σ : R →+* R)) hψ0 ?_
    have : (σ : R →+* R).comp (algebraMap (Polynomial K) R) = algebraMap (Polynomial K) R :=
      RingHom.ext σ.commutes
    rw [RingHom.comp_assoc, this]
    exact hψ0

end KLOS.HilbertRatFunc

end
