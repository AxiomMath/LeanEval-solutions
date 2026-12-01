module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPairCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYonedaProof
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadAV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPairProofAux2

set_option maxSynthPendingDepth 3

/-!
# (S3) `spread_pair`: assembly from S0 (Yoneda), S1 (`spread_abelianVariety`) and the core
`spread_hom_core` (S2, S2').
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable (k₀ : Type u) [Field k₀] (L : Type u) [Field L] [Algebra k₀ L]

/-- **(S) Spreading out of a pair (EGA IV §8), strong form.**  `L/k₀` algebraic, `S` a `k₀`-algebra,
`J → Spec S` a group scheme, and `(B', τ')` a point-level pair over `L`.  Then there are a finite
subextension `k₁ ⊆ L`, an abelian variety `B₁/k₁`, a point-level pair `τ₁` over `k₁`, and a group
isomorphism `e_R : B₁(R) ≃ B'(R)` for every `L`-algebra `R` (natural in `R`) with
`τ'(e x) = τ₁(x)`.  Consumers: `descend_constantPair` (NTD, `S = k[X]_f` after the base shrink) and
E123's `spread_trace_pair` (Galois equivariance follows since `τ₁` is defined over `k₁`). -/
theorem spread_pair_ge [Algebra.IsAlgebraic k₀ L] (S : Type u) [CommRing S] [Algebra k₀ S] [Algebra.FiniteType k₀ S]
    (J : Over (Spec (CommRingCat.of S))) [GrpObj J] [LocallyOfFinitePresentation J.hom]
    (B' : Over (Spec (CommRingCat.of L))) [GrpObj B'] [IsCommMonObj B']
    [AlgebraicGeometry.IsAbelianVariety L B']
    (P' : PtsPairData k₀ S J L B') (m : IntermediateField k₀ L) [FiniteDimensional k₀ m] :
    ∃ (k₁ : IntermediateField k₀ L) (_ : m ≤ k₁) (_ : FiniteDimensional k₀ k₁)
      (B₁ : Over (Spec (CommRingCat.of k₁))) (_ : GrpObj B₁) (_ : IsCommMonObj B₁)
      (_ : AlgebraicGeometry.IsAbelianVariety k₁ B₁) (P₁ : PtsPairData k₀ S J k₁ B₁)
      (e : ∀ {R : Type u} [CommRing R] (θ : L →+* R),
        PtsAt B₁ (θ.comp (algebraMap k₁ L)) ≃* PtsAt B' θ),
      (∀ {R R' : Type u} [CommRing R] [CommRing R'] (θ : L →+* R) (ρ : R →+* R')
        (x : PtsAt B₁ (θ.comp (algebraMap k₁ L))),
        e (ρ.comp θ) (PtsAt.map B₁ ρ (RingHom.comp_assoc (algebraMap k₁ L) θ ρ).symm x) =
          PtsAt.map B' ρ rfl (e θ x)) ∧
      ∀ {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
        (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
        (x : PtsAt B₁ (θ.comp (algebraMap k₁ L))),
        P'.τ θ ψ h (e θ x) =
          P₁.τ (θ.comp (algebraMap k₁ L)) ψ (by rw [RingHom.comp_assoc]; exact h) x := by
  obtain ⟨k₁₀, hfd, B₀, g₀, hcomm₀, hav₀, ⟨ε⟩⟩ := spread_abelianVariety (k₀ := k₀) L B'
  obtain ⟨σ, hσ, hσeq⟩ := exists_sch_of_ptsPair k₀ L S J B' P'
  let f : BbcG (algebraMap k₁₀ L) B₀ ⟶ B' := ε.hom.hom.hom
  haveI hf : IsMonHom f := inferInstanceAs (IsMonHom ε.hom.hom.hom)
  haveI hfi : IsIso f := ⟨⟨ε.inv.hom.hom, by
    exact congrArg (fun t => t.hom.hom) ε.hom_inv_id, by
    exact congrArg (fun t => t.hom.hom) ε.inv_hom_id⟩⟩
  let σ' : Bbc k₀ L S (BbcG (algebraMap k₁₀ L) B₀) ⟶ Jbc k₀ L S J :=
    (Over.pullback (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := L) (B := S))))).map f ≫ σ
  haveI : IsMonHom σ' := by
    haveI := isMonHom_bbc_map k₀ L S f
    show IsMonHom (_ ≫ σ)
    infer_instance
  obtain ⟨k₂, hle, hm₂, hfd₂, σ₂, hσ₂, hcore⟩ := spread_hom_core_ge k₀ L S J k₁₀ m B₀ σ'
  let incl : k₁₀ →+* k₂ := (IntermediateField.inclusion hle).toRingHom
  have hc : (algebraMap k₂ L).comp incl = algebraMap k₁₀ L := rfl
  haveI hav₂ : AlgebraicGeometry.IsAbelianVariety k₂ (BbcG incl B₀) := by
    letI : Algebra k₁₀ k₂ := incl.toAlgebra
    exact isAbelianVariety_pullbackObj (K := k₂) B₀
  haveI : IsCommMonObj (BbcG incl B₀) :=
    isCommMonObj_of_isProper_of_geometricallyIntegral (BbcG incl B₀)
  refine ⟨k₂, hm₂, hfd₂, BbcG incl B₀, inferInstance, inferInstance, hav₂,
    ptsPairOfSch k₀ k₂ S J (BbcG incl B₀) σ₂,
    fun {R} _ θ => ePts (algebraMap k₁₀ L) incl (algebraMap k₂ L) hc B₀ f θ, ?_, ?_⟩
  · intro R R' _ _ θ ρ x
    exact ePts_map (algebraMap k₁₀ L) incl (algebraMap k₂ L) hc B₀ f θ ρ _ rfl _ x
  · intro R _ θ ψ h x
    have h1 := hcore θ ψ h (pullProj incl B₀ (θ.comp (algebraMap k₂ L))
      (comp_comp_incl (algebraMap k₁₀ L) incl (algebraMap k₂ L) hc θ) x)
    rw [pullLift_pullProj] at h1
    rw [← hσeq]
    show evalSch k₀ L S J B' σ θ ψ h (pullLift (algebraMap k₁₀ L) B₀ θ rfl (pullProj incl B₀
      (θ.comp (algebraMap k₂ L)) (comp_comp_incl (algebraMap k₁₀ L) incl (algebraMap k₂ L) hc θ)
      x) ≫ f) = _
    rw [← evalSch_precomp k₀ L S J f σ θ ψ h]
    exact h1

/-- **(S) Spreading out of a pair**, without the prescribed subextension. -/
theorem spread_pair [Algebra.IsAlgebraic k₀ L] (S : Type u) [CommRing S] [Algebra k₀ S] [Algebra.FiniteType k₀ S]
    (J : Over (Spec (CommRingCat.of S))) [GrpObj J] [LocallyOfFinitePresentation J.hom]
    (B' : Over (Spec (CommRingCat.of L))) [GrpObj B'] [IsCommMonObj B']
    [AlgebraicGeometry.IsAbelianVariety L B']
    (P' : PtsPairData k₀ S J L B') :
    ∃ (k₁ : IntermediateField k₀ L) (_ : FiniteDimensional k₀ k₁)
      (B₁ : Over (Spec (CommRingCat.of k₁))) (_ : GrpObj B₁) (_ : IsCommMonObj B₁)
      (_ : AlgebraicGeometry.IsAbelianVariety k₁ B₁) (P₁ : PtsPairData k₀ S J k₁ B₁)
      (e : ∀ {R : Type u} [CommRing R] (θ : L →+* R),
        PtsAt B₁ (θ.comp (algebraMap k₁ L)) ≃* PtsAt B' θ),
      (∀ {R R' : Type u} [CommRing R] [CommRing R'] (θ : L →+* R) (ρ : R →+* R')
        (x : PtsAt B₁ (θ.comp (algebraMap k₁ L))),
        e (ρ.comp θ) (PtsAt.map B₁ ρ (RingHom.comp_assoc (algebraMap k₁ L) θ ρ).symm x) =
          PtsAt.map B' ρ rfl (e θ x)) ∧
      ∀ {R : Type u} [CommRing R] (θ : L →+* R) (ψ : S →+* R)
        (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
        (x : PtsAt B₁ (θ.comp (algebraMap k₁ L))),
        P'.τ θ ψ h (e θ x) =
          P₁.τ (θ.comp (algebraMap k₁ L)) ψ (by rw [RingHom.comp_assoc]; exact h) x := by
  haveI : FiniteDimensional k₀ (⊥ : IntermediateField k₀ L) := inferInstance
  obtain ⟨k₁, _, hfd, B₁, g₁, c₁, hab₁, P₁, e, h1, h2⟩ := spread_pair_ge k₀ L S J B' P' ⊥
  exact ⟨k₁, hfd, B₁, g₁, c₁, hab₁, P₁, e, h1, h2⟩

end KLOS.Descent

end
