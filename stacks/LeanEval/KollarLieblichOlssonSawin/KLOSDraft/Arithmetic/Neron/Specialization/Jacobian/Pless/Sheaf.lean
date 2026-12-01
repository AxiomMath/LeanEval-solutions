module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.Statements
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.Pless.PointedField
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Precoverage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Compat.FunctorToTypes

set_option maxSynthPendingDepth 3

/-!
# `Pic⁰_{C/K}` is an fppf sheaf (L1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Opposite

universe u

namespace KLOS.Neron.Spec.Pless

variable {K : Type u} [Field K] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (CommRingCat.of K))) (fb : B.obj hX ⟶ B.obj hk)
  {L : Type u} [Field L] [Algebra K L] (hL : B.Contains (Spec (CommRingCat.of L)))

/-- A covering sieve of a field object contains a morphism from a field object over an extension
field. -/
theorem exists_fieldPoint_of_mem_topology (R : Sieve (fieldObj B hk L hL))
    (hR : R ∈ BigFppfOver.topology B (Spec (CommRingCat.of K)) hk (fieldObj B hk L hL)) :
    ∃ (L' : Type u) (_ : Field L') (_ : Algebra K L') (_ : Algebra L L')
      (_ : IsScalarTower K L L') (hL' : B.Contains (Spec (CommRingCat.of L')))
      (j : fieldObj B hk L' hL' ⟶ fieldObj B hk L hL),
      R.arrows j ∧ B.inclusion.map j.left = Spec.map (CommRingCat.ofHom (algebraMap L L')) := by
  classical
  obtain ⟨I, W, m, harr, -, -, hsurj⟩ := exists_family_of_mem_topology B _ hk hR
  obtain ⟨x0⟩ : Nonempty (B.inclusion.obj (fieldObj B hk L hL).left) :=
    inferInstanceAs (Nonempty (Spec (CommRingCat.of L)))
  obtain ⟨i, w, hw⟩ := hsurj x0
  let Y : Scheme.{u} := B.inclusion.obj (W i)
  let L' : Type u := Y.residueField w
  have hL' : B.Contains (Spec (CommRingCat.of L')) :=
    BigFppfSite.residueField_spec_contains B (W i).property w
  let q : Spec (CommRingCat.of L') ⟶ Spec (CommRingCat.of L) :=
    Y.fromSpecResidueField w ≫ B.inclusion.map (m i)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : L →+* L', q = Spec.map (CommRingCat.ofHom ρ) :=
    ⟨(Scheme.Spec.preimage q).unop.hom, by
      simpa [CommRingCat.ofHom_hom] using (Scheme.Spec.map_preimage q).symm⟩
  letI : Algebra L L' := ρ.toAlgebra
  letI : Algebra K L' := (ρ.comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hcomm : q ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L')) := by
    rw [hρ, ← Spec.map_comp]; rfl
  let j : fieldObj B hk L' hL' ⟶ fieldObj B hk L hL :=
    Over.homMk (ObjectProperty.homMk q) (by
      apply ObjectProperty.hom_ext
      exact hcomm)
  refine ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, hL', j, ?_, ?_⟩
  · let k : fieldObj B hk L' hL' ⟶ Over.mk (m i ≫ (fieldObj B hk L hL).hom) :=
      Over.homMk (ObjectProperty.homMk (Y.fromSpecResidueField w)) (by
        apply ObjectProperty.hom_ext
        exact hcomm)
    have hjk : j = k ≫ (Over.homMk (m i) : Over.mk (m i ≫ (fieldObj B hk L hL).hom) ⟶
        fieldObj B hk L hL) := by
      apply Over.OverMorphism.ext
      rfl
    rw [hjk]
    exact R.downward_closed (harr i) k
  · exact hρ

section Key

variable [IsCurve K (B.inclusion.map fb)] [GeometricallyIrreducible (B.inclusion.map fb)]
  [Smooth (B.inclusion.map fb)] [IsProper (B.inclusion.map fb)]
  [IsProjectiveVariety K (B.inclusion.map fb)]

/-- **Degree zero is a local condition**: if the restrictions of `t ∈ Pic_{C/K}(T)` along all arrows
of a covering sieve are of degree zero, so is `t`. -/
theorem isDegZero_of_sieve {T : BigFppfOver B (Spec (CommRingCat.of K)) hk}
    (t : (picardFunctor B hX hk fb).obj (op T)) (S : Sieve T)
    (hS : S ∈ BigFppfOver.topology B (Spec (CommRingCat.of K)) hk T)
    (h : ∀ ⦃U : BigFppfOver B (Spec (CommRingCat.of K)) hk⦄ (f : U ⟶ T), S.arrows f →
      IsDegZero B hX hk fb U ((picardFunctor B hX hk fb).map f.op t)) :
    IsDegZero B hX hk fb T t := by
  intro L _ _ hL x hpt
  obtain ⟨τ, hτ⟩ := hpt
  have hR : S.pullback x ∈ BigFppfOver.topology B (Spec (CommRingCat.of K)) hk
      (fieldObj B hk L hL) := GrothendieckTopology.pullback_stable _ x hS
  obtain ⟨L', _, _, _, _, hL', j, hj, hjleft⟩ :=
    exists_fieldPoint_of_mem_topology B hk hL _ hR
  have hdz := h (j ≫ x) hj
  have hpt' : ∃ τ' : Spec (CommRingCat.of L') ⟶ baseChange B hX hk fb (fieldObj B hk L' hL'),
      τ' ≫ fieldCurve B hX hk fb L' hL' = 𝟙 _ := by
    have hw : B.inclusion.map j.left ≫ B.inclusion.map (fieldObj B hk L hL).hom =
        B.inclusion.map (fieldObj B hk L' hL').hom := by
      rw [← Functor.map_comp]; exact congrArg _ (Over.w j)
    refine ⟨pullback.lift (B.inclusion.map j.left ≫ τ ≫ pullback.fst _ _) (𝟙 _) ?_,
      pullback.lift_snd _ _ _⟩
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc τ, hτ]
    simpa using hw
  obtain ⟨y', hy', e'⟩ := hdz L' hL' (𝟙 _) hpt'
  obtain ⟨y, hy⟩ := surjective_toPicardFunctorHom_of_pointed B hX hk fb hL τ hτ
    ((picardFunctor B hX hk fb).map x.op t)
  refine ⟨y, ?_, hy⟩
  have h1 : toPicardFunctorHom B hX hk fb (fieldObj B hk L' hL') (picardMap B hX hk fb j y) =
      toPicardFunctorHom B hX hk fb (fieldObj B hk L' hL') y' := by
    rw [e']
    have hnat := toPicardFunctor_app_naturality B hX hk fb j y
    have hcomp := FunctorToTypes.map_comp_apply (picardFunctor B hX hk fb) x.op j.op t
    have hid := FunctorToTypes.map_id_apply (picardFunctor B hX hk fb) (X := op (fieldObj B hk L' hL'))
      ((picardFunctor B hX hk fb).map (j ≫ x).op t)
    refine hnat.trans ?_
    change (picardFunctor B hX hk fb).map j.op (toPicardFunctorHom B hX hk fb _ y) = _
    rw [hy]
    refine Eq.trans ?_ hid.symm
    exact hcomp.symm
  have h2 : picardMap B hX hk fb j y = y' :=
    injective_toPicardFunctorHom_field B hX hk fb L' hL' h1
  rw [KLOS.Neron.Spec.Pointed.mem_picDegZero_iff (fieldCurve B hX hk fb L hL)
    (topologicalKrullDim_fieldCurve_le B hX hk fb L hL)]
  have hd := ofSchemeDegree_picardMap_fieldObj B hX hk fb hL hL' j y
  rw [h2] at hd
  rw [KLOS.Neron.Spec.Pointed.mem_picDegZero_iff (fieldCurve B hX hk fb L' hL')
    (topologicalKrullDim_fieldCurve_le B hX hk fb L' hL')] at hy'
  exact hd.symm.trans hy'

/-- **(L1) `F⁰ = Pic⁰_{C/K}` is an fppf sheaf.** -/
theorem isSheaf_degZeroFunctor :
    Presheaf.IsSheaf (BigFppfOver.topology B (Spec (CommRingCat.of K)) hk)
      (degZeroFunctor B hX hk fb) := by
  have hF := isSheaf_picardFunctor B hX hk fb
  rw [isSheaf_iff_isSheaf_of_type] at hF ⊢
  intro T S hS x hx
  let x' : Presieve.FamilyOfElements (picardFunctor B hX hk fb) S.arrows :=
    fun U f hf => (x f hf).1
  have hx' : x'.Compatible := by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hgf
    exact congrArg Subtype.val (hx g₁ g₂ h₁ h₂ hgf)
  obtain ⟨t, ht, huniq⟩ := hF S hS x' hx'
  have hdz : IsDegZero B hX hk fb T t :=
    isDegZero_of_sieve B hX hk fb t S hS (fun U f hf => by
      have := ht f hf
      change (picardFunctor B hX hk fb).map f.op t = _ at this
      rw [this]
      exact (x f hf).2)
  refine ⟨⟨t, hdz⟩, fun U f hf => Subtype.ext (ht f hf), fun t₂ ht₂ => ?_⟩
  exact Subtype.ext (huniq t₂.1 (fun U f hf => congrArg Subtype.val (ht₂ f hf)))

end Key

end KLOS.Neron.Spec.Pless

end
