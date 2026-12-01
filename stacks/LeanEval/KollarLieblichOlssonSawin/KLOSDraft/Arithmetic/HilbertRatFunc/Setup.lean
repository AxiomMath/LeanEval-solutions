module

public import Mathlib.FieldTheory.RatFunc.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.SetupAux1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.SetupAux2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.SetupAux3

set_option maxSynthPendingDepth 3

/-!
# The specialization ring attached to a finite Galois extension of `K(T)`

Let `K` be a field of characteristic `0`, `A = K[T]`, `F = K(T)`, and `N/F` finite Galois with a
primitive element `ζ`. After rescaling `ζ` to an integral element `ζ' = b ζ` (`b ∈ A`) with minimal
polynomial `p0 ∈ A[Z]` (monic, irreducible), and inverting some `s ∈ A`, the ring
`R = A[1/s][ζ'] ≅ (AdjoinRoot p0)[1/s] ⊂ N` contains all the finitely many coefficients one cares
about and is stable under `Gal(N/F)`. For `c ∈ K` with `s(c) ≠ 0` and `p0(c, Z)` irreducible over `K`,
ring homomorphisms `R → K̄` over `T ↦ c` exist and form one `Gal(K̄/K)`-orbit.
-/

@[expose] public noncomputable section

open Polynomial

universe u v

namespace KLOS.HilbertRatFunc

/-- The ring homomorphism `K[T] → L`, `T ↦ c`. -/
def specHom (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L] (c : K) :
    Polynomial K →+* L :=
  (algebraMap K L).comp (Polynomial.evalRingHom c)

/-- Main output of the construction. See the module docstring.
`g0 ∈ K[T][t][X]` (given through its image `Γ`-product in `N[t][X]`). -/
theorem exists_setup (K : Type*) [Field K] [CharZero K]
    (g0 : (Polynomial (Polynomial K))[X])
    (N : Type u) [Field N] [Algebra (RatFunc K) N] [FiniteDimensional (RatFunc K) N]
    [IsGalois (RatFunc K) N]
    (Ω : Type v) [Field Ω] [IsAlgClosed Ω] [Algebra N Ω]
    (Γ : Finset ((Polynomial N)[X])) (hne : Γ.Nonempty)
    (hmon : ∀ g ∈ Γ, g.Monic)
    (hprod : g0.map (Polynomial.mapRingHom
      ((algebraMap (RatFunc K) N).comp (algebraMap (Polynomial K) (RatFunc K)))) = ∏ g ∈ Γ, g)
    (hirr : ∀ g ∈ Γ, Irreducible (g.map (Polynomial.mapRingHom (algebraMap N Ω))))
    (htrans : ∀ g ∈ Γ, ∀ g' ∈ Γ, ∃ σ : N ≃ₐ[RatFunc K] N,
      g.map (Polynomial.mapRingHom (σ : N →+* N)) = g') :
    ∃ (s : Polynomial K) (p0 : (Polynomial K)[X]) (R : Type u) (_ : CommRing R) (_ : IsDomain R)
      (_ : Algebra (Polynomial K) R) (Γ' : Finset ((Polynomial R)[X])),
      s ≠ 0 ∧ Γ'.Nonempty ∧ p0.Monic ∧ 0 < p0.natDegree ∧
      Irreducible (p0.map (algebraMap (Polynomial K) (RatFunc K))) ∧
      (∀ g ∈ Γ', g.Monic) ∧
      g0.map (Polynomial.mapRingHom (algebraMap (Polynomial K) R)) = ∏ g ∈ Γ', g ∧
      (∃ ι : R →+* Ω, Function.Injective ι ∧ ∀ g ∈ Γ', Irreducible (g.map (Polynomial.mapRingHom ι))) ∧
      (∀ g ∈ Γ', ∀ g' ∈ Γ', ∃ σ : R ≃ₐ[Polynomial K] R,
        g.map (Polynomial.mapRingHom (σ : R →+* R)) = g') ∧
      (∀ r : R, r ≠ 0 → ∃ a : Polynomial K, a ≠ 0 ∧ ∀ c : K, a.eval c ≠ 0 →
        ∀ ψ : R →+* AlgebraicClosure K,
          ψ.comp (algebraMap (Polynomial K) R) = specHom K (AlgebraicClosure K) c → ψ r ≠ 0) ∧
      (∀ c : K, s.eval c ≠ 0 → Irreducible (p0.map (Polynomial.evalRingHom c)) →
        (∃ ψ : R →+* AlgebraicClosure K,
          ψ.comp (algebraMap (Polynomial K) R) = specHom K (AlgebraicClosure K) c) ∧
        ∀ ψ ψ' : R →+* AlgebraicClosure K,
          ψ.comp (algebraMap (Polynomial K) R) = specHom K (AlgebraicClosure K) c →
          ψ'.comp (algebraMap (Polynomial K) R) = specHom K (AlgebraicClosure K) c →
          ∃ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
            ψ' = (τ : AlgebraicClosure K →+* AlgebraicClosure K).comp ψ) := by
  classical
  letI : Algebra (Polynomial K) N :=
    ((algebraMap (RatFunc K) N).comp (algebraMap (Polynomial K) (RatFunc K))).toAlgebra
  haveI : IsScalarTower (Polynomial K) (RatFunc K) N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hA : Function.Injective (algebraMap (Polynomial K) N) :=
    (algebraMap (RatFunc K) N).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨ζ, hint, hζ⟩ := exists_integral_generator (Polynomial K) (RatFunc K) N
  let coeffs : Finset N := Γ.biUnion fun g => g.support.biUnion fun i =>
    (g.coeff i).support.image fun j => (g.coeff i).coeff j
  let T : Finset N := coeffs ∪ Finset.univ.image fun σ : N ≃ₐ[RatFunc K] N => σ ζ
  obtain ⟨s, hs, hsT⟩ := exists_mul_mem_adjoin_finset (A := Polynomial K) hζ T
  have hcoeff : ∀ g ∈ Γ, ∀ i j, (g.coeff i).coeff j ∈ ringS hA ζ hs := by
    intro g hg i j
    by_cases h : (g.coeff i).coeff j = 0
    · rw [h]; exact Subalgebra.zero_mem _
    · apply mem_ringS_of_mul_mem hA hs
      apply hsT
      apply Finset.mem_union_left
      simp only [coeffs, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨g, hg, i, ?_, j, ?_, rfl⟩
      · rw [mem_support_iff]; intro h0; apply h; rw [h0, coeff_zero]
      · rwa [mem_support_iff]
  have hσS : ∀ σ : N ≃ₐ[RatFunc K] N, ∀ x ∈ ringS hA ζ hs, σ x ∈ ringS hA ζ hs := by
    intro σ x hx
    refine map_mem_ringS hA hs ((σ.restrictScalars (Polynomial K)) : N →ₐ[Polynomial K] N) ?_ hx
    apply mem_ringS_of_mul_mem hA hs
    apply hsT
    apply Finset.mem_union_right
    exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩
  set S := ringS hA ζ hs with hSdef
  let v : S →+* N := S.val.toRingHom
  have hv : Function.Injective v := Subtype.val_injective
  have hMinj : Function.Injective (Polynomial.map (Polynomial.mapRingHom v)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ hv)
  have hlift : ∀ g ∈ Γ, ∃ g' : (Polynomial S)[X], g'.map (Polynomial.mapRingHom v) = g := by
    intro g hg
    have : g ∈ Polynomial.lifts (Polynomial.mapRingHom v) := by
      rw [lifts_iff_coeff_lifts]
      intro i
      have : g.coeff i ∈ Polynomial.lifts v := by
        rw [lifts_iff_coeff_lifts]
        intro j
        exact ⟨⟨_, hcoeff g hg i j⟩, rfl⟩
      rw [mem_lifts] at this
      obtain ⟨q, hq⟩ := this
      exact ⟨q, hq⟩
    rwa [mem_lifts] at this
  choose! L hL using hlift
  have hLinj : Set.InjOn L Γ := fun g1 h1 g2 h2 h => by rw [← hL g1 h1, ← hL g2 h2, h]
  refine ⟨s, minpoly (Polynomial K) ζ, S, inferInstance, inferInstance, inferInstance, Γ.image L,
    hs, hne.image L, minpoly.monic hint, minpoly.natDegree_pos hint, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hint]
    exact minpoly.irreducible hint.tower_top
  · intro g' hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact Polynomial.monic_of_injective (Polynomial.map_injective _ hv)
      (by rw [hL g hg]; exact hmon g hg)
  · apply hMinj
    have hvA : v.comp (algebraMap (Polynomial K) S) =
        (algebraMap (RatFunc K) N).comp (algebraMap (Polynomial K) (RatFunc K)) :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.map_map, Polynomial.mapRingHom_comp, hvA, hprod, Polynomial.map_prod,
      Finset.prod_image hLinj]
    exact (Finset.prod_congr rfl fun g hg => hL g hg).symm
  · refine ⟨(algebraMap N Ω).comp v, (algebraMap N Ω).injective.comp hv, ?_⟩
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    rw [← Polynomial.mapRingHom_comp, ← Polynomial.map_map, hL g hg]
    exact hirr g hg
  · intro g1' h1 g2' h2
    obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨g2, hg2, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨σ, hσ⟩ := htrans g1 hg1 g2 hg2
    let σR := restrictEquiv S (σ.restrictScalars (Polynomial K)) (fun x hx => hσS σ x hx)
      (fun x hx => hσS σ.symm x hx)
    refine ⟨σR, hMinj ?_⟩
    have hc : v.comp (σR : S →+* S) = (σ : N →+* N).comp v := RingHom.ext fun _ => rfl
    rw [Polynomial.map_map, Polynomial.mapRingHom_comp, hc, ← Polynomial.mapRingHom_comp,
      ← Polynomial.map_map, hL g1 hg1, hL g2 hg2, hσ]
  · intro r hr
    have halg : IsAlgebraic (Polynomial K) r := by
      rw [← isAlgebraic_algHom_iff S.val Subtype.val_injective]
      exact (IsFractionRing.isAlgebraic_iff (Polynomial K) (RatFunc K) N).2
        (Algebra.IsAlgebraic.isAlgebraic _)
    obtain ⟨q, hq0, hq⟩ := exists_aeval_eq_zero_coeff_zero_ne_zero hr halg
    refine ⟨q.coeff 0, hq0, fun c hc ψ hψ => map_ne_zero_of_aeval_eq_zero hq ψ ?_⟩
    rw [← RingHom.comp_apply, hψ]
    simpa [specHom] using hc
  · intro c hc hirrc
    obtain ⟨⟨ψL, hψL⟩, huniq⟩ := loc_spec K (minpoly _ ζ) (minpoly.monic hint)
      (minpoly.natDegree_pos hint) s c hc hirrc
    let e := AlgEquiv.ofInjective (locMap hA ζ hs) (locMap_injective hA hs hint)
    have he : (e : LocR ζ s →+* S).comp (algebraMap (Polynomial K) (LocR ζ s)) =
        algebraMap (Polynomial K) S := RingHom.ext e.commutes
    have he' : (e.symm : S →+* LocR ζ s).comp (algebraMap (Polynomial K) S) =
        algebraMap (Polynomial K) (LocR ζ s) := RingHom.ext e.symm.commutes
    refine ⟨⟨ψL.comp (e.symm : S →+* LocR ζ s), ?_⟩, ?_⟩
    · rw [RingHom.comp_assoc, he', hψL]
      rfl
    · intro ψ ψ' hψ hψ'
      have key : ∀ χ : S →+* AlgebraicClosure K,
          χ.comp (algebraMap (Polynomial K) S) = specHom K (AlgebraicClosure K) c →
          (χ.comp (e : LocR ζ s →+* S)).comp (algebraMap (Polynomial K) (LocR ζ s)) =
            (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c) := by
        intro χ hχ
        rw [RingHom.comp_assoc, he, hχ]
        rfl
      obtain ⟨τ, hτ⟩ := huniq _ _ (key ψ hψ) (key ψ' hψ')
      refine ⟨τ, RingHom.ext fun x => ?_⟩
      have := congrArg (fun f => f (e.symm x)) hτ
      simp only [RingHom.comp_apply] at this
      have hx : (e : LocR ζ s →+* S) (e.symm x) = x := e.apply_symm_apply x
      rwa [hx] at this

end KLOS.HilbertRatFunc

end
