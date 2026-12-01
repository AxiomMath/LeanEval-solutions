module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FiniteExtensionNormPolynomial

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Norm polynomial as a product over conjugates

For a finite extension `K/F`, the norm polynomial `normLinearPolynomial` of `x` factors over an algebraic closure as the product over embeddings of `K`, and over Galois conjugates when `K/F` is Galois
(in particular for finite fields).
-/

@[expose] public section

namespace ChowlaAndTwinPrimeOverFqT
open Polynomial Module IntermediateField
open scoped Polynomial Classical BigOperators
noncomputable section

variable {F L K E : Type*} [Field F] [Field L] [Field K] [Field E]

/-- The minimal polynomial of a power-basis generator is the product over its embeddings. -/
theorem powerBasis_map_minpoly_eq_prod_embeddings [Algebra F L] [Algebra F E]
    (pb : PowerBasis F L) (hsplit : ((minpoly F pb.gen).map (algebraMap F E)).Splits)
    (hsep : IsSeparable F pb.gen) :
    (minpoly F pb.gen).map (algebraMap F E) =
      (@Finset.univ _ (PowerBasis.AlgHom.fintype pb)).prod (fun σ : L →ₐ[F] E => X-C (σ pb.gen)) := by
  rw [@Fintype.prod_equiv (L →ₐ[F] E) _ _ (PowerBasis.AlgHom.fintype pb) _ _ pb.liftEquiv'
    (fun σ => X-C (σ pb.gen)) (fun x => X-C (x : E)) ?_]
  · rw [Finset.prod_mem_multiset,Finset.prod_eq_multiset_prod,Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots (.map hsep))]
    · exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq
        ((minpoly.monic pb.isIntegral_gen).map _) hsplit.natDegree_eq_card_roots.symm).symm
    · intro x; rfl
  · intro σ
    simp only [PowerBasis.liftEquiv'_apply_coe]

/-- Restriction of embeddings repeats each simple-extension factor with the tower degree. -/
theorem prod_linear_embeddings_eq_finrank_pow [Algebra F L] [Algebra F K] [Algebra L K]
    [IsScalarTower F L K] [Algebra F E] [IsAlgClosed E]
    [Algebra.IsSeparable F K] [FiniteDimensional F K] (pb : PowerBasis F L) :
    (∏ σ : K →ₐ[F] E, (X-C (σ (algebraMap L K pb.gen)))) =
      ((@Finset.univ _ (PowerBasis.AlgHom.fintype pb)).prod
        fun σ : L →ₐ[F] E => X-C (σ pb.gen))^finrank L K := by
  have : FiniteDimensional L K := FiniteDimensional.right F L K
  have : Algebra.IsSeparable L K := Algebra.isSeparable_tower_top_of_isSeparable F L K
  let : Fintype (L →ₐ[F] E) := PowerBasis.AlgHom.fintype pb
  rw [Fintype.prod_equiv algHomEquivSigma
    (fun σ : K →ₐ[F] E => X-C (σ (algebraMap L K pb.gen)))
    (fun σ => X-C (σ.1 pb.gen)),
    ←Finset.univ_sigma_univ,Finset.prod_sigma,←Finset.prod_pow]
  · refine Finset.prod_congr rfl fun σ _ => ?_
    let : Algebra L E := σ.toRingHom.toAlgebra
    simp only [Finset.prod_const,Finset.card_univ]
    congr
    exact AlgHom.card L K E
  · intro σ
    simp only [algHomEquivSigma,Equiv.coe_fn_mk,AlgHom.domRestrict,AlgHom.comp_apply,
      IsScalarTower.coe_toAlgHom']

variable (F K E) [Algebra F K] [FiniteDimensional F K]

/-- Mapping the norm polynomial to an algebraic closure gives all extension embeddings. -/
theorem normLinearPolynomial_map_eq_prod_embeddings [Algebra F E] [IsAlgClosed E]
    [Algebra.IsSeparable F K] (x : K) :
    (normLinearPolynomial F K x).map (algebraMap F E)=
      ∏ σ : K →ₐ[F] E, (X-C (σ x)) := by
  let hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  have hsep : IsSeparable F pb.gen := by
    have := Algebra.isSeparable_tower_bot_of_isSeparable F F⟮x⟯ K
    exact Algebra.IsSeparable.isSeparable F _
  rw [normLinearPolynomial_eq_minpoly_pow_adjoin,Polynomial.map_pow]
  have hm : minpoly F pb.gen=minpoly F x := by
    simpa only [pb,adjoin.powerBasis_gen] using IntermediateField.minpoly_gen F x
  rw [←hm,powerBasis_map_minpoly_eq_prod_embeddings pb (IsAlgClosed.splits _) hsep,
    ←prod_linear_embeddings_eq_finrank_pow (K := K) pb]
  simp only [pb,adjoin.powerBasis_gen,AdjoinSimple.algebraMap_gen]

/-- Over a finite Galois extension the norm polynomial is the product over Galois conjugates. -/
theorem normLinearPolynomial_map_eq_prod_automorphisms [IsGalois F K] (x : K) :
    (normLinearPolynomial F K x).map (algebraMap F K)=
      ∏ σ : Gal(K/F), (X-C (σ x)) := by
  apply Polynomial.map_injective (algebraMap K (AlgebraicClosure K))
    (FaithfulSMul.algebraMap_injective K (AlgebraicClosure K))
  rw [Polynomial.map_map,←IsScalarTower.algebraMap_eq F K (AlgebraicClosure K),
    normLinearPolynomial_map_eq_prod_embeddings]
  simp only [Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rw [← Fintype.prod_equiv (Normal.algHomEquivAut F (AlgebraicClosure K) K)]
  intro σ
  simp only [Normal.algHomEquivAut,AlgHom.restrictNormal',Equiv.coe_fn_mk,
    AlgEquiv.coe_ofBijective,AlgHom.restrictNormal_commutes,Algebra.algebraMap_self,RingHom.id_apply]

/-- The Galois product formula needs no extra hypotheses for a finite extension field. -/
theorem normLinearPolynomial_map_eq_prod_finiteField [Finite K] (x : K) :
    (normLinearPolynomial F K x).map (algebraMap F K)=
      ∏ σ : Gal(K/F), (X-C (σ x)) :=
  normLinearPolynomial_map_eq_prod_automorphisms F K x

end
end ChowlaAndTwinPrimeOverFqT
