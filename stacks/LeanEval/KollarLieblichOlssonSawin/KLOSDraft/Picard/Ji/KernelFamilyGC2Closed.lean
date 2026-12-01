module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelExtBCA

set_option maxSynthPendingDepth 3

/-!
# Flat base change of a stalk at a closed point

For `f : X ⟶ Spec k` locally of finite type (`k` perfect) and a base change `W = X ×_k Spec L`,
the stalk of `W` at a point `x` over a closed point `β` of `X` has maximal ideal `m_β · O_{W,x}` and
the same Krull dimension as `O_{X,β}`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

universe u

namespace KLOS.Ji.BC

/-- A flat local map of Noetherian local rings whose closed fibre is regular of dimension `0` has
`m_R S = m_S` and the same Krull dimension. -/
theorem map_maximalIdeal_eq_of_closedFibre_dim_zero (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing S] [IsNoetherianRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] (hflat : Module.Flat R S)
    (hreg : IsRegularLocalRing (ClosedFibre R S)) (hdim : ringKrullDim (ClosedFibre R S) = 0) :
    (maximalIdeal R).map (algebraMap R S) = maximalIdeal S ∧
      ringKrullDim S = ringKrullDim R := by
  refine ⟨?_, ?_⟩
  · refine le_antisymm (ClosedFibre.mapMaximalIdeal_le R S) fun a ha => ?_
    have hsf : (maximalIdeal (ClosedFibre R S)).spanFinrank = 0 := by
      have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := ClosedFibre R S)
      rw [hdim] at h
      exact_mod_cast h
    have hbot : maximalIdeal (ClosedFibre R S) = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp hsf
    have h1 : Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S)) a ∈
        maximalIdeal (ClosedFibre R S) := by
      have h2 : (maximalIdeal S).map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))) =
          maximalIdeal (ClosedFibre R S) :=
        map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
      exact h2.le (Ideal.mem_map_of_mem _ ha)
    rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact h1
  · rw [ringKrullDim_eq_add_ringKrullDim_closedFibre R S hflat, hdim, add_zero]

/-- The local rings of the spectrum of an Artinian ring have Krull dimension `0`. -/
theorem ringKrullDim_stalk_spec_of_isArtinianRing (R : Type u) [CommRing R] [IsArtinianRing R]
    (z : Spec (CommRingCat.of R)) :
    ringKrullDim ((Spec (CommRingCat.of R)).presheaf.stalk z) = 0 := by
  haveI : z.asIdeal.IsPrime := z.isPrime
  haveI : IsArtinianRing (Localization.AtPrime z.asIdeal) :=
    IsArtinianRing.localization_artinian z.asIdeal.primeCompl _
  rw [ringKrullDim_eq_of_ringEquiv (Spec.stalkIso (CommRingCat.of R) z).commRingCatIsoToRingEquiv]
  exact (ringKrullDimZero_iff_ringKrullDim_eq_zero (R := Localization.AtPrime z.asIdeal)).mp
    inferInstance

/-- **Flat base change of a stalk at a closed point.**  Let `f : X ⟶ Spec k` be locally of finite
type over a perfect field, `W = X ×_k Spec L` (as the pullback square `hW`), and `x ∈ W` lie over a
closed point `β = g x` of `X`.  Then `m_β · O_{W,x} = m_x` and `dim O_{W,x} = dim O_{X,β}`. -/
theorem stalk_max_map_of_isPullback {k L : Type u} [Field k] [Field L] [Algebra k L]
    [PerfectField k] {X W : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (g : W ⟶ X) (s : W ⟶ Spec (.of L))
    (hW : IsPullback s g (Spec.map (CommRingCat.ofHom (algebraMap k L))) f)
    (x : W) (hβ : IsClosed ({g x} : Set X)) :
    Ideal.map (g.stalkMap x).hom (maximalIdeal (X.presheaf.stalk (g x))) =
        maximalIdeal (W.presheaf.stalk x) ∧
      ringKrullDim (W.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (g x)) := by
  let h := Spec.map (CommRingCat.ofHom (algebraMap k L))
  haveI : Flat h := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (RingHom.flat_algebraMap_iff).mpr inferInstance
  haveI : Flat g := MorphismProperty.of_isPullback hW inferInstance
  haveI : LocallyOfFiniteType s := MorphismProperty.of_isPullback hW.flip inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian s
  -- the residue field of `β` is finite over `k`
  obtain ⟨ψ, hψ, hcomp⟩ := exists_residueField_structure f (g x)
  letI : Algebra k (X.residueField (g x)) := ψ.hom.toAlgebra
  haveI : Algebra.EssFiniteType k (X.residueField (g x)) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact hψ
  haveI : Algebra.FiniteType k (X.residueField (g x)) := by
    have h1 := isClosed_singleton_iff_isClosedImmersion.mp hβ
    have h2 : LocallyOfFiniteType (Spec.map ψ) := by
      rw [← hcomp]; infer_instance
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at h2
    exact h2
  haveI : Module.Finite k (X.residueField (g x)) :=
    finite_of_finite_type_of_isJacobsonRing k _
  -- the fibre of `g` over `β` is `Spec (L ⊗ κ(β))`
  have hP : IsPullback (pullback.fst g (X.fromSpecResidueField (g x)) ≫ s)
      (pullback.snd g (X.fromSpecResidueField (g x))) h
      (Spec.map (CommRingCat.ofHom (algebraMap k (X.residueField (g x))))) := by
    have h1 := IsPullback.paste_horiz
      (IsPullback.of_hasPullback g (X.fromSpecResidueField (g x))) hW
    rw [hcomp] at h1
    exact h1
  let e : g.fiber (g x) ≅ Spec (CommRingCat.of (L ⊗[k] X.residueField (g x))) :=
    hP.isoPullback ≪≫ pullbackSpecIso k L (X.residueField (g x))
  haveI : IsRegularRing (L ⊗[k] X.residueField (g x)) := isRegularRing_tensor_field k _ L
  haveI : Module.Finite L (L ⊗[k] X.residueField (g x)) := inferInstance
  haveI : IsArtinianRing (L ⊗[k] X.residueField (g x)) :=
    IsArtinianRing.of_finite L (L ⊗[k] X.residueField (g x))
  have hreg := isRegularLocalRing_stalk_spec (L ⊗[k] X.residueField (g x)) (e.hom (g.asFiber x))
  have hF := IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap (g.asFiber x))).commRingCatIsoToRingEquiv
  have hdim0 : ringKrullDim ((g.fiber (g x)).presheaf.stalk (g.asFiber x)) = 0 := by
    exact (ringKrullDim_eq_of_ringEquiv
      (asIso (e.hom.stalkMap (g.asFiber x))).commRingCatIsoToRingEquiv).symm.trans
      (ringKrullDim_stalk_spec_of_isArtinianRing _ _)
  letI : Algebra (X.presheaf.stalk (g x)) (W.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (X.presheaf.stalk (g x)) (W.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  haveI : Module.Flat (X.presheaf.stalk (g x)) (W.presheaf.stalk x) := Flat.stalkMap g x
  have e2 := quotientStalkEquivFiberStalk g x
  exact map_maximalIdeal_eq_of_closedFibre_dim_zero _ _ inferInstance
    (IsRegularLocalRing.of_ringEquiv e2.symm) ((ringKrullDim_eq_of_ringEquiv e2).trans hdim0)

end KLOS.Ji.BC
