module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.SetupAux1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.SetupAux2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.SetupAux3

set_option maxSynthPendingDepth 3

/-!
# Auxiliary: clearing denominators in `F[θ]` and specialization homomorphisms
-/

@[expose] public noncomputable section

open Polynomial IntermediateField KLOS.HilbertRatFunc

namespace KLOS.Descent

theorem exists_mul_eq_aeval {A F N : Type*} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field N] [Algebra F N] [Algebra A N] [IsScalarTower A F N]
    (θ x : N) (hx : x ∈ Algebra.adjoin F {θ}) :
    ∃ t : A, t ≠ 0 ∧ ∃ B : A[X], algebraMap A N t * x = aeval θ B := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q, rfl⟩ := hx
  obtain ⟨b, hb, hbq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
  refine ⟨b, nonZeroDivisors.ne_zero hb, IsLocalization.integerNormalization (nonZeroDivisors A) q, ?_⟩
  change _ = aeval θ _
  rw [← Polynomial.aeval_map_algebraMap F, hbq, ← IsScalarTower.algebraMap_smul F b q,
    smul_eq_C_mul, map_mul, aeval_C, IsScalarTower.algebraMap_apply A F N]
  rfl

theorem exists_spec_hom (K : Type*) [Field K] {E : Type*} [Field E] [Algebra (Polynomial K) E]
    (hA : Function.Injective (algebraMap (Polynomial K) E)) {ζ : E}
    (hint : IsIntegral (Polynomial K) ζ) {s : Polynomial K} (hs : s ≠ 0) (c : K)
    (hc : s.eval c ≠ 0) (hirr : Irreducible ((minpoly (Polynomial K) ζ).map (evalRingHom c))) :
    ∃ ψ : ringS hA ζ hs →+* AlgebraicClosure K,
      ∀ a : Polynomial K, ψ (algebraMap (Polynomial K) _ a) = algebraMap K _ (a.eval c) := by
  obtain ⟨⟨ψL, hψL⟩, -⟩ := loc_spec K (minpoly _ ζ) (minpoly.monic hint)
    (minpoly.natDegree_pos hint) s c hc hirr
  let e := AlgEquiv.ofInjective (locMap hA ζ hs) (locMap_injective hA hs hint)
  have he' : (e.symm : ringS hA ζ hs →+* LocR ζ s).comp
      (algebraMap (Polynomial K) (ringS hA ζ hs)) =
      algebraMap (Polynomial K) (LocR ζ s) := RingHom.ext e.symm.commutes
  refine ⟨ψL.comp (e.symm : ringS hA ζ hs →+* LocR ζ s), fun a => ?_⟩
  have := congrArg (fun f => f a) hψL
  have h2 := congrArg (fun f => f a) he'
  simp only [RingHom.comp_apply] at this h2 ⊢
  rw [h2, this]
  rfl

end KLOS.Descent

end
