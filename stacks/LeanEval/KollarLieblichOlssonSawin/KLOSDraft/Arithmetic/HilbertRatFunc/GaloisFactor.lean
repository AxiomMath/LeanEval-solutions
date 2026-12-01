module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.GaloisFactorAux

set_option maxSynthPendingDepth 3

/-!
# Absolute factorization of a monic irreducible `f ∈ F[t][X]` in characteristic `0`

Over `Ω = AlgebraicClosure F` the monic polynomial `f ∈ F[t][X]`, irreducible over `F[t]`, factors
as a product of pairwise distinct monic irreducibles `g ∈ Ω[t][X]`; they are permuted
transitively by `Gal(Ω/F)`, and all their coefficients lie in a finite Galois subextension `N`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

theorem exists_galois_factorization (F : Type*) [Field F] [CharZero F]
    (f : (Polynomial F)[X]) (hm : f.Monic) (hirr : Irreducible f) :
    ∃ N : IntermediateField F (AlgebraicClosure F), FiniteDimensional F N ∧ IsGalois F N ∧
      ∃ Γ : Finset ((Polynomial N)[X]),
        (∀ g ∈ Γ, g.Monic) ∧
        f.map (Polynomial.mapRingHom (algebraMap F N)) = ∏ g ∈ Γ, g ∧
        (∀ g ∈ Γ, Irreducible (g.map (Polynomial.mapRingHom (algebraMap N (AlgebraicClosure F))))) ∧
        (∀ g ∈ Γ, ∀ g' ∈ Γ, ∃ σ : N ≃ₐ[F] N, g.map (Polynomial.mapRingHom (σ : N →+* N)) = g') := by
  classical
  set Ω := AlgebraicClosure F
  set f' := f.map (mapRingHom (algebraMap F Ω))
  obtain ⟨Γ0, hΓ0, hprod, hcomp⟩ :=
    exists_monic_factors f' (hm.map _) (squarefree_map_of_irreducible f hm hirr)
  have htrans := act_transitive f hirr Γ0 hΓ0 hprod hcomp
  -- the finite set of all coefficients of the factors
  let S : Finset Ω := Γ0.biUnion fun g => g.coeffs.biUnion fun c => c.coeffs
  let K0 : IntermediateField F Ω := IntermediateField.adjoin F (S : Set Ω)
  haveI : FiniteDimensional F K0 :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let N : IntermediateField F Ω := IntermediateField.normalClosure F K0 Ω
  have hS : ∀ g ∈ Γ0, ∀ n m, (g.coeff n).coeff m ∈ Set.range (algebraMap N Ω) := by
    intro g hg n m
    by_cases h0 : (g.coeff n).coeff m = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    have hn : g.coeff n ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
    have hx : (g.coeff n).coeff m ∈ S := Finset.mem_biUnion.mpr ⟨g, hg,
      Finset.mem_biUnion.mpr ⟨_, coeff_mem_coeffs hn, coeff_mem_coeffs h0⟩⟩
    have : (g.coeff n).coeff m ∈ N :=
      IntermediateField.le_normalClosure K0 (IntermediateField.subset_adjoin F _ hx)
    exact ⟨⟨_, this⟩, rfl⟩
  have hinj : Function.Injective (Polynomial.map (mapRingHom (algebraMap N Ω))) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ (algebraMap N Ω).injective)
  refine ⟨N, inferInstance, inferInstance,
    Γ0.preimage (Polynomial.map (mapRingHom (algebraMap N Ω))) hinj.injOn, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rw [Finset.mem_preimage] at hg
    exact monic_of_injective (Polynomial.map_injective _ (algebraMap N Ω).injective) (hΓ0 _ hg).1
  · apply hinj
    rw [Polynomial.map_map, mapRingHom_comp, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod,
      Finset.prod_preimage _ _ hinj.injOn (fun g => g), hprod]
    intro g hg hnot
    exact absurd (exists_map_eq_of_coeff_mem _ g (hS g hg)) (by simpa using hnot)
  · intro g hg
    rw [Finset.mem_preimage] at hg
    exact (hΓ0 _ hg).2.1
  · intro g hg g' hg'
    rw [Finset.mem_preimage] at hg hg'
    obtain ⟨σ', hσ'⟩ := htrans _ hg _ hg'
    refine ⟨σ'.restrictNormal N, hinj ?_⟩
    rw [← hσ', act, Polynomial.map_map, Polynomial.map_map, mapRingHom_comp, mapRingHom_comp]
    congr 2
    ext x
    exact AlgEquiv.restrictNormal_commutes σ' N x

end KLOS.HilbertRatFunc

end
