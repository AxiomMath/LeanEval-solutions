module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4PicSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4P2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, line-bundle half of spreading out: skeleton with sub-leaves (all proved)

See `blueprint/B-LNT-G3-glueB4.md` ("Line-bundle skeleton").  Leaves (sizes are Lean-line estimates):

* **P (`exists_stage_pic`)**: generic Pic spreading for a qcqs scheme over a field `k₁` and `K/k₁`:
  every invertible sheaf on `X₀ ×_{k₁} K` comes from `X₀ ×_{k₁} k₂`, `k₂ ⊆ K` finitely generated over
  `k₁`.  Subleaves P1 (sections/units spread, `exists_stage_section`, 0.4–0.7k), P2 (finite
  trivialising affine cover that is a pullback from a stage, `exists_stage_trivialising_cover`,
  0.6–1k), P3 (cocycle spreads and glues to an invertible sheaf at a stage, 0.8–1.5k).
  Alternative route S: bridge `Space.exists_isInvertibleModule_stage_model` (StacksDraft), 2–3k.
* **I (`famSpread_isPullback`)**: `famScheme K R π` is the base change of `famScheme k₁ Rr π`
  (0.3–0.5k).
* **A (`exists_spread`)**: assembly from `exists_spread_algebra`, P and I (0.3–0.5k): the stage `k₂`
  of P replaces `k₁` and `Rr` by `k₂ ⊗_{k₁} Rr`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct
  Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.Descent.Glue


section Fam

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- The structure morphism `T_{k₁} ×_{k₁} Spec Rr ⟶ Spec k₁`. -/
def famToSpec (π : T ⟶ U) (k₁ Rr : Type u) [Field k₁] [Algebra k k₁] [CommRing Rr]
    [Algebra k₁ Rr] : famScheme (j := j) k₁ Rr π ⟶ Spec (CommRingCat.of k₁) :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- **I (the family scheme is a base change).**  For `e : K ⊗_{k₁} Rr ≃ R`,
`T_K ×_K Spec R = (T_{k₁} ×_{k₁} Spec Rr) ×_{k₁} Spec K`, the projection being `famSpread`.
Size 0.3–0.5k (`pullback_pasting`, `Spec` of tensor product). -/
theorem famSpread_isPullback (k₁ K : Type u) [Field k₁] [Field K] [Algebra k k₁] [Algebra k K]
    [Algebra k₁ K] [IsScalarTower k k₁ K] (Rr R : Type u) [CommRing Rr] [CommRing R]
    [Algebra k₁ Rr] [Algebra K R] (e : K ⊗[k₁] Rr ≃ₐ[K] R)
    (hφ : (e.toRingEquiv.toRingHom.comp
          (Algebra.TensorProduct.includeRight : Rr →ₐ[k₁] K ⊗[k₁] Rr).toRingHom).comp
            (algebraMap k₁ Rr) = (algebraMap K R).comp (algebraMap k₁ K)) :
    IsPullback (famSpread (j := j) (π := π) k₁ K Rr R
        (e.toRingEquiv.toRingHom.comp
          (Algebra.TensorProduct.includeRight : Rr →ₐ[k₁] K ⊗[k₁] Rr).toRingHom) hφ)
      (famToSpec (j := j) π K R) (famToSpec (j := j) π k₁ Rr)
      (Spec.map (CommRingCat.ofHom (algebraMap k₁ K))) := by
  classical
  set g1 : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k₁) :=
    Spec.map (CommRingCat.ofHom (algebraMap k₁ K)) with hg1
  set φ : Rr →+* R := e.toRingEquiv.toRingHom.comp
    (Algebra.TensorProduct.includeRight : Rr →ₐ[k₁] K ⊗[k₁] Rr).toRingHom with hφdef
  -- square A : `T_K = T_{k₁} ×_{k₁} K`
  have hA : IsPullback (baseChangeStageMap (j := j) (π := π) k₁ K) (pullback.snd _ _)
      (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k k₁)) g1 := by
    have h0 : IsPullback (baseChangeStageMap (j := j) (π := π) k₁ K ≫ pullback.fst _ _)
        (pullback.snd _ _) (π ≫ j ≫ P1.toSpec k) (g1 ≫ specExt k k₁) := by
      have e1 : baseChangeStageMap (j := j) (π := π) k₁ K ≫
          pullback.fst (π ≫ j ≫ P1.toSpec k) (specExt k k₁) = pullback.fst _ _ :=
        pullback.lift_fst _ _ _
      have e2 : g1 ≫ specExt k k₁ = specExt k K := spec_map_tower k k₁ K
      rw [e1, e2]
      exact IsPullback.of_hasPullback _ _
    exact IsPullback.of_right h0 (baseChangeStageMap_snd (j := j) (π := π) k₁ K)
      (IsPullback.of_hasPullback _ _)
  -- square B : `Spec R = Spec K ×_{k₁} Spec Rr`
  have hpush : IsPushout (CommRingCat.ofHom (algebraMap k₁ K))
      (CommRingCat.ofHom (algebraMap k₁ Rr))
      (CommRingCat.ofHom (algebraMap K R)) (CommRingCat.ofHom φ) := by
    refine (CommRingCat.isPushout_tensorProduct k₁ K Rr).of_iso (Iso.refl _) (Iso.refl _)
      (Iso.refl _) e.toRingEquiv.toCommRingCatIso (by simp) (by simp) ?_ ?_
    · refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
      have := e.commutes a
      simpa [Algebra.TensorProduct.includeLeftRingHom, Algebra.TensorProduct.algebraMap_apply]
        using this
    · refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
      simp [hφdef]
  have hB := AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _ hpush
  have h1 : IsPullback (pullback.fst (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k K))
        (Spec.map (CommRingCat.ofHom (algebraMap K R))))
      (pullback.snd (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k K))
        (Spec.map (CommRingCat.ofHom (algebraMap K R))))
      (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k K))
      (Spec.map (CommRingCat.ofHom (algebraMap K R))) := IsPullback.of_hasPullback _ _
  have hout := IsPullback.paste_horiz h1.flip hB.flip
  have hX0 := (IsPullback.of_hasPullback
    (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k k₁))
    (Spec.map (CommRingCat.ofHom (algebraMap k₁ Rr)))).flip
  have e3 : famSpread (j := j) (π := π) k₁ K Rr R φ hφ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ) := pullback.lift_snd _ _ _
  have e4 : baseChangeStageMap (j := j) (π := π) k₁ K ≫
      pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k k₁) =
      pullback.snd _ _ ≫ g1 := baseChangeStageMap_snd (j := j) (π := π) k₁ K
  have outer : IsPullback (famSpread (j := j) (π := π) k₁ K Rr R φ hφ ≫ pullback.snd _ _)
      (pullback.fst _ _) (Spec.map (CommRingCat.ofHom (algebraMap k₁ Rr)))
      (baseChangeStageMap (j := j) (π := π) k₁ K ≫
        pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k k₁)) := by
    rw [e3, e4]; exact hout
  have hl := IsPullback.of_right outer (pullback.lift_fst _ _ _) hX0
  exact hl.paste_vert hA

end Fam

section PhiCompat

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U} {f : k[X]}

/-- **Φ-continuity hypothesis** (to be discharged from `ModelAJ.aj_natural` of W-pic):
the Jacobian data over `K` is compatible with that over a subfield `k₁ ⊆ K`: classes of `P0_{k₁}`
pull back into `P0_K` and `Φ_K ∘ pullback = SecMap ∘ Φ_{k₁}`. -/
def PhiCompat {h : Setting k U T j π} {c : Chart (j ≫ P1.toSpec k) f} (R : RelJacobian h c)
    (K : Type u) [Field K] [Algebra k K] (D : RelJacobianK h c R K) (k₁ : IntermediateField k K)
    (D₁ : RelJacobianK h c R k₁) : Prop :=
  ∀ x : D₁.P0,
    ∃ hx : pullbackPicardHom (baseChangeStageMap (j := j) (π := π) (k₁ : Type u) K) (x : _) ∈ D.P0,
      D.Φ (Multiplicative.ofAdd ⟨_, hx⟩) =
        SecMap f R.J (IntermediateField.val k₁) (D₁.Φ (Multiplicative.ofAdd x))

end PhiCompat


end KLOS.Descent.Glue

end
