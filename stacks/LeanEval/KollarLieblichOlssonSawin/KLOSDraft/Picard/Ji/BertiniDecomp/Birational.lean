module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Dimension
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import StacksFrontier.AlgebraicGeometry.BirationalCurveFinite.Basic

set_option maxSynthPendingDepth 3

/-!
# Birational integral schemes of finite type have the same dimension

If `p : X' ⟶ X` is a morphism of integral schemes, locally of finite type over `k`, which is an
isomorphism over a nonempty open `U ⊆ X`, then `dim X' = dim X`
(both are the transcendence degree of the function field, `topologicalKrullDim_eq_trdeg`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

theorem dim_eq_of_isIso_restrict {X' X : Scheme.{u}} [IsIntegral X'] [IsIntegral X]
    {k : Type u} [Field k] (g : X ⟶ Spec (.of k)) [LocallyOfFiniteType g] (p : X' ⟶ X)
    [LocallyOfFiniteType (p ≫ g)] (U : X.Opens) (hU : (U : Set X).Nonempty)
    [IsIso (p ∣_ U)] : topologicalKrullDim X' = topologicalKrullDim X := by
  have hηU : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using hU)
  have hV : ((p ⁻¹ᵁ U : X'.Opens) : Set X').Nonempty := by
    obtain ⟨v, hv⟩ := (p ∣_ U).surjective ⟨genericPoint X, hηU⟩
    exact ⟨v.1, v.2⟩
  have hη'U : genericPoint X' ∈ p ⁻¹ᵁ U :=
    ((genericPoint_spec X').mem_open_set_iff (p ⁻¹ᵁ U).isOpen).2 (by simpa using hV)
  have hgen : IsGenericPoint (p (genericPoint X')) (Set.univ : Set X) := by
    obtain ⟨v, hv⟩ := (p ∣_ U).surjective ⟨genericPoint X, hηU⟩
    have hpv : p v.1 = genericPoint X := by simpa using congrArg Subtype.val hv
    have h1 : p (genericPoint X') ⤳ genericPoint X := by
      rw [← hpv]
      exact ((genericPoint_specializes v.1).map p.continuous)
    show closure {p (genericPoint X')} = Set.univ
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec X).def]
    exact (specializes_iff_closure_subset.1 h1)
  have h1 := topologicalKrullDim_eq_trdeg_residueField k X g _ hgen
  have h2 := topologicalKrullDim_eq_trdeg_residueField k X' (p ≫ g) _ (genericPoint_spec X')
  rw [h1, h2]
  haveI : IsOpenImmersion ((p ⁻¹ᵁ U).ι ≫ p) := by
    rw [← morphismRestrict_ι p U]; infer_instance
  have hiso : IsIso (p.residueFieldMap (genericPoint X')) := by
    let w : (p ⁻¹ᵁ U).toScheme := ⟨genericPoint X', hη'U⟩
    have key : ∀ y : X', (p ⁻¹ᵁ U).ι w = y → IsIso (p.residueFieldMap y) := by
      rintro y rfl
      haveI hc : IsIso (p.residueFieldMap ((p ⁻¹ᵁ U).ι w) ≫ (p ⁻¹ᵁ U).ι.residueFieldMap w) := by
        rw [← Scheme.residueFieldMap_comp]
        exact Scheme.instIsIsoCommRingCatResidueFieldMapOfIsOpenImmersion _ _
      haveI hb : IsIso ((p ⁻¹ᵁ U).ι.residueFieldMap w) :=
        Scheme.instIsIsoCommRingCatResidueFieldMapOfIsOpenImmersion (p ⁻¹ᵁ U).ι _
      exact IsIso.of_isIso_comp_right (p.residueFieldMap ((p ⁻¹ᵁ U).ι w))
        ((p ⁻¹ᵁ U).ι.residueFieldMap w)
    exact key _ (by simp [w])
  letI : Algebra k (X.residueField (p (genericPoint X'))) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ X.Γevaluation (p (genericPoint X'))).hom.toAlgebra
  letI : Algebra k (X'.residueField (genericPoint X')) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (p ≫ g).appTop ≫ X'.Γevaluation (genericPoint X')).hom.toAlgebra
  let φ : X.residueField (p (genericPoint X')) →ₐ[k] X'.residueField (genericPoint X') :=
    { toRingHom := (p.residueFieldMap (genericPoint X')).hom
      commutes' := fun a => by
        have := congrArg (fun m : CommRingCat.Hom _ _ => m.hom a)
          (show ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ X.Γevaluation (p (genericPoint X'))) ≫
              p.residueFieldMap (genericPoint X') =
            (Scheme.ΓSpecIso (.of k)).inv ≫ (p ≫ g).appTop ≫ X'.Γevaluation (genericPoint X') by
            rw [Scheme.Hom.comp_appTop]
            simp only [Category.assoc, Scheme.Γevaluation_naturality])
        exact this }
  have hbij : Function.Bijective φ := (ConcreteCategory.isIso_iff_bijective _).1 hiso
  rw [(AlgEquiv.ofBijective φ hbij).trdeg_eq]

/-- An integral scheme locally of finite type over a field, of dimension `≥ 1`, is not finite
(a finite Jacobson space is discrete, so has dimension `0`). -/
theorem not_finite_of_one_le_dim {X : Scheme.{u}} {k : Type u} [Field k] (g : X ⟶ Spec (.of k))
    [LocallyOfFiniteType g] (hdim : 1 ≤ topologicalKrullDim X) : ¬ Finite X := by
  intro hfin
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace g
  haveI : DiscreteTopology X := inferInstance
  have := Stacks.Topology.Dimension.topologicalKrullDim_le_zero_of_quasiSober_of_t1Space (S := X)
  exact absurd (hdim.trans this) (by decide)

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] {m : ℕ}

/-- A graph closure of a variety of dimension `≥ 1` with finite base locus has the dimension of `X`. -/
theorem IsGraphClosure.dim_eq_aux {X' : Scheme.{u}} {p : X' ⟶ X}
    {q : X' ⟶ projectiveSpaceOver m (Spec (.of k))} {σ : Fin (m + 1) → Γ(L, ⊤)}
    (hG : IsGraphClosure σ f X' p q) (hX : NPVar X k f)
    (hB : (baseLocus σ).Finite) (hdim : 1 ≤ topologicalKrullDim X) :
    topologicalKrullDim X' = topologicalKrullDim X := by
  haveI := hG.isIntegral
  haveI := hX.isIntegral
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_isProjectiveHom hX.proj
  haveI := hG.isIso_over
  haveI := hG.isProper_p
  haveI : LocallyOfFiniteType p := inferInstance
  haveI : LocallyOfFiniteType (p ≫ f) := inferInstance
  refine dim_eq_of_isIso_restrict f p (baseFreeOpen σ) ?_
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have huniv : baseLocus σ = Set.univ := by
    have : (baseLocus σ)ᶜ = ∅ := hne
    simpa using this
  rw [huniv] at hB
  exact not_finite_of_one_le_dim f hdim (Set.finite_univ_iff.1 hB)

end KLOS.Ji

end
