module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.Core

set_option maxSynthPendingDepth 3

/-!
# Datum form of `HilbertRatFunc.core` (no Hilbertianity needed)

For `g ∈ K[T][t][X]` monic and irreducible over `K(T)[t]`, there is a single polynomial `p0 ∈ K[T][X]`
and `b ≠ 0` such that `b(c) ≠ 0` and `p0(c)` irreducible imply `g(c)` irreducible.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

open KLOS.HilbertRatFunc

theorem core_datum (K : Type*) [Field K] [CharZero K]
    (g : (Polynomial (Polynomial K))[X]) (hm : g.Monic)
    (hirr : Irreducible (g.map (Polynomial.mapRingHom
      (algebraMap (Polynomial K) (RatFunc K))))) :
    ∃ (p0 : (Polynomial K)[X]) (b : Polynomial K), b ≠ 0 ∧ Irreducible p0 ∧ 0 < p0.natDegree ∧
      (p0.map (algebraMap (Polynomial K) (RatFunc K))).Separable ∧
      ∀ c : K, b.eval c ≠ 0 → Irreducible (p0.map (Polynomial.evalRingHom c)) →
        Irreducible (g.map (Polynomial.mapRingHom (Polynomial.evalRingHom c))) := by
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
  have h0 : s * a * a' ≠ 0 := mul_ne_zero (mul_ne_zero hs ha0) ha'0
  refine ⟨p0, s * a * a', h0, hp0irrA, hp0d, hsep, fun c hcbad hcH => ?_⟩
  simp only [ne_eq, Polynomial.eval_mul, mul_eq_zero, not_or] at hcbad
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

end KLOS.Descent

end
