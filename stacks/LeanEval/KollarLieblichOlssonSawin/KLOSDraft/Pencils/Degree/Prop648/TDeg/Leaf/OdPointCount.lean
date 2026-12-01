module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.CurveLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.HasDivClass
public import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.MultiplePointSectionDimension
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.DivisorDegreeTwist
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegreeFormula
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FirstChernClassSurjective

set_option maxSynthPendingDepth 3

/-!
# Count for `intersectionNumber_OD_point`: `dim_k Γ(V(t^m), 𝒪) = m [κ(t) : k]`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical TopologicalSpace

universe u

namespace KLOS.P648.TDeg.Leaf

variable {Γ : Scheme.{u}} [IsIntegral Γ] [IsLocallyNoetherian Γ] [IsNormal Γ]

/-- `divisorIdeal (m t) = (ideal of the reduced closed point t)^m`. -/
theorem divisorIdeal_multPrime_eq_pow (t : CodimOne Γ) (ht : IsClosed ({t.1} : Set Γ)) (m : ℕ) :
    KLOS.divisorIdeal (KLOS.multPrime m t) =
      (Scheme.IdealSheafData.vanishingIdeal (⟨{t.1}, ht⟩ : Closeds Γ)) ^ m := by
  apply IdealSheafData.eq_of_stalk_eq
  intro x
  rw [KLOS.stalk_divisorIdeal, IdealSheafData.stalk_pow]
  by_cases hx : x = t.1
  · subst hx
    rw [IdealSheafData.stalk_vanishingIdeal_singleton _ ht]
    have := KLOS.stalkOrderIdeal_genericPoint (KLOS.multPrime m t) (codimOneEquivPrimeDivisor Γ t)
    rw [genericPoint_codimOneEquivPrimeDivisor, KLOS.multPrime_val, if_pos rfl] at this
    simpa using this
  · have hsupp : x ∉ (Scheme.IdealSheafData.vanishingIdeal (⟨{t.1}, ht⟩ : Closeds Γ)).support := by
      rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hx
    rw [IdealSheafData.stalk_eq_top_of_notMem_support _ hsupp, Ideal.top_pow]
    refine (KLOS.stalkOrderIdeal_eq_top_iff _ (fun Z => ?_) x).2 fun Z hZ => ?_
    · rw [KLOS.multPrime_val]; split_ifs <;> simp
    · by_contra hne
      rw [KLOS.multPrime_val] at hne
      have hZt : Z = codimOneEquivPrimeDivisor Γ t := by
        by_contra h; exact hne (if_neg h)
      subst hZt
      rw [genericPoint_codimOneEquivPrimeDivisor] at hZ
      have := specializes_iff_mem_closure.1 hZ
      rw [ht.closure_eq] at this
      exact hx this

/-- The degree of a reduced closed point: `dim_k Γ({t}, 𝒪) = [κ(t) : k]`. -/
theorem finrank_globalSections_point {k : Type u} [Field k] (gΓ : Γ ⟶ Spec (.of k)) (t : Γ)
    (ht : IsClosed ({t} : Set Γ)) (W : Γ.IdealSheafData)
    (hW : W = Stacks.Chow.integralComponentAt t) :
    letI : Algebra k Γ(W.subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (W.subschemeι ≫ gΓ).appTop).hom.toAlgebra
    Module.finrank k Γ(W.subscheme, ⊤) = gΓ.residueDegree t := by
  subst hW
  haveI : IsIntegral (Stacks.Chow.integralComponentAt t).subscheme :=
    Stacks.Chow.isIntegral_integralComponentAt t
  haveI : Subsingleton (Stacks.Chow.integralComponentAt t).subscheme := by
    refine ⟨fun a b => ?_⟩
    have hr : ∀ z, (Stacks.Chow.integralComponentAt t).subschemeι.base z = t := fun z => by
      have : (Stacks.Chow.integralComponentAt t).subschemeι.base z ∈
          (closure {t} : Set Γ) := by
        rw [← Stacks.Chow.coe_support_integralComponentAt,
          ← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨z, rfl⟩
      rwa [ht.closure_eq] at this
    exact (Stacks.Chow.integralComponentAt t).subschemeι.isEmbedding.injective
      ((hr a).trans (hr b).symm)
  have h1 := Stacks.Chow.residueDegree_eq_finrank_globalSections k
    ((Stacks.Chow.integralComponentAt t).subschemeι ≫ gΓ) (genericPoint _)
  have h2 := Stacks.Chow.residueDegree_of_bijective_residueFieldMap_comp
    (Stacks.Chow.integralComponentAt t).subschemeι gΓ (genericPoint _)
    (Stacks.Chow.bijective_residueFieldMap_of_isClosedImmersion _ _)
  have h3 : (Stacks.Chow.integralComponentAt t).subschemeι.base (genericPoint _) = t := by
    exact Stacks.Chow.genericPointOf_integralComponentAt t
  rw [h3] at h2
  exact (h1.symm.trans h2)

/-- The two spellings of the residue degree agree. -/
theorem residueDegree_eq {k : Type u} [Field k] (gΓ : Γ ⟶ Spec (.of k)) (t : Γ) :
    gΓ.residueDegree t = Stacks.EtaleCohomology.residueDegree gΓ t := by
  rw [Stacks.Chow.residueDegree_eq_finrank_residueField k gΓ t]
  rfl

/-- **Count.** `dim_k Γ(D, 𝒪_D) = m [κ(t):k]` for `D = V(t^m)`. -/
theorem finrank_divisor_point {k : Type u} [Field k] (gΓ : Γ ⟶ Spec (.of k)) [IsProper gΓ]
    (hdim : topologicalKrullDim Γ = 1) (t : CodimOne Γ) (m : ℕ)
    [hD : Stacks.Divisors.IsEffectiveCartierDivisor (KLOS.divisorIdeal (KLOS.multPrime m t))] :
    letI : Algebra k Γ((KLOS.divisorIdeal (KLOS.multPrime m t)).subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫
        ((KLOS.divisorIdeal (KLOS.multPrime m t)).subschemeι ≫ gΓ).appTop).hom.toAlgebra
    Module.finrank k Γ((KLOS.divisorIdeal (KLOS.multPrime m t)).subscheme, ⊤) =
      m * Stacks.EtaleCohomology.residueDegree gΓ t.1 := by
  have ht : IsClosed ({t.1} : Set Γ) := isClosed_of_coheight_eq_one gΓ hdim t.1 t.2
  rcases m with _ | n
  · -- `m = 0`: the divisor is empty
    letI : Algebra k Γ((KLOS.divisorIdeal (KLOS.multPrime 0 t)).subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫
        ((KLOS.divisorIdeal (KLOS.multPrime 0 t)).subschemeι ≫ gΓ).appTop).hom.toAlgebra
    haveI : IsEmpty (KLOS.divisorIdeal (KLOS.multPrime 0 t)).subscheme := by
      refine ⟨fun z => ?_⟩
      have hx : (KLOS.divisorIdeal (KLOS.multPrime 0 t)).subschemeι.base z ∈
          (KLOS.divisorIdeal (KLOS.multPrime 0 t)).support := by
        rw [← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨z, rfl⟩
      refine (IdealSheafData.stalk_eq_top_iff_not_mem_support _ _).1 ?_ hx
      rw [KLOS.stalk_divisorIdeal]
      refine (KLOS.stalkOrderIdeal_eq_top_iff _ (fun Z => ?_) _).2 fun Z _ => ?_
      · rw [KLOS.multPrime_val]; split_ifs <;> simp
      · rw [KLOS.multPrime_val]; split_ifs <;> simp
    haveI : Subsingleton Γ((KLOS.divisorIdeal (KLOS.multPrime 0 t)).subscheme, ⊤) :=
      inferInstance
    exact Module.finrank_zero_of_subsingleton.trans (zero_mul _).symm
  · have e := divisorIdeal_multPrime_eq_pow t ht (n + 1)
    have hPe : Scheme.IdealSheafData.vanishingIdeal (⟨{t.1}, ht⟩ : Closeds Γ) =
        Stacks.Chow.integralComponentAt t.1 := by
      unfold Stacks.Chow.integralComponentAt
      congr 1
      exact (Closeds.ext (by simp [ht.closure_eq])).symm
    haveI : IsDiscreteValuationRing (Γ.presheaf.stalk t.1) :=
      isDiscreteValuationRing_stalk_of_coheight_eq_one t.2
    haveI hPc : Stacks.Divisors.IsEffectiveCartierDivisor
        (Scheme.IdealSheafData.vanishingIdeal (⟨{t.1}, ht⟩ : Closeds Γ)) :=
      isEffectiveCartierDivisor_vanishingIdeal_of_isDiscreteValuationRing ht
    have hrd := finrank_globalSections_point gΓ t.1 ht _ hPe
    generalize hDg : KLOS.divisorIdeal (KLOS.multPrime (n + 1) t) = D at hD ⊢
    rw [hDg] at e
    subst e
    set P := Scheme.IdealSheafData.vanishingIdeal (⟨{t.1}, ht⟩ : Closeds Γ) with hP
    have h2 := divisorInvertibleDegree_pow_succ k gΓ hdim.le P hPc n
    have h1 := invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections k gΓ hdim.le
      (P ^ (n + 1))
    have h3 := invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections k gΓ hdim.le P
    have h4 : invertibleCurveDegree k gΓ hdim.le
        (Stacks.Divisors.modulesInvertibleSheaf (P ^ (n + 1))) =
        divisorInvertibleDegree k gΓ (P ^ (n + 1)) := rfl
    have h5 : invertibleCurveDegree k gΓ hdim.le (Stacks.Divisors.modulesInvertibleSheaf P) =
        divisorInvertibleDegree k gΓ P := rfl
    rw [residueDegree_eq] at hrd
    rw [h4, h2, ← h5, h3] at h1
    rw [← hrd]
    exact_mod_cast h1.symm

end KLOS.P648.TDeg.Leaf

end
