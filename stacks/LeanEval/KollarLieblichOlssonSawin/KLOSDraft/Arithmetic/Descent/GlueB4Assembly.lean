module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4Line
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4Tower
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4PicSpread

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-!
# G3-glue-B4: assembly of `exists_spread_pts`

From `exists_spread_algebra_pts` (algebra), `exists_stage_pic` (generic Pic spreading) and
`famSpread_isPullback`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct
  Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Descent

universe u

namespace KLOS.Descent.Glue

section Helpers

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

theorem tens_compat (k₁ K Rr R : Type u) [Field k₁] [Field K] [Algebra k₁ K] [CommRing Rr]
    [CommRing R] [Algebra k₁ Rr] [Algebra K R] (e : K ⊗[k₁] Rr ≃ₐ[K] R) :
    (e.toRingEquiv.toRingHom.comp
          (Algebra.TensorProduct.includeRight : Rr →ₐ[k₁] K ⊗[k₁] Rr).toRingHom).comp
            (algebraMap k₁ Rr) = (algebraMap K R).comp (algebraMap k₁ K) := by
  ext x
  simp only [RingHom.comp_apply, AlgEquiv.toRingEquiv_toRingHom, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgEquiv.coe_ringEquiv]
  have : (Algebra.TensorProduct.includeRight : Rr →ₐ[k₁] K ⊗[k₁] Rr) (algebraMap k₁ Rr x) =
      algebraMap K (K ⊗[k₁] Rr) (algebraMap k₁ K x) := by
    rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
    simp [Algebra.TensorProduct.tmul_one_eq_one_tmul]
  rw [this]
  exact e.commutes _

@[reassoc (attr := simp)] theorem baseChangeStageMap_fst (k₁ K : Type u) [Field k₁] [Field K]
    [Algebra k k₁] [Algebra k K] [Algebra k₁ K] [IsScalarTower k k₁ K] :
    baseChangeStageMap (j := j) (π := π) k₁ K ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem baseChangeStageMap_comp (k₁ k₂ K : Type u) [Field k₁] [Field k₂] [Field K]
    [Algebra k k₁] [Algebra k k₂] [Algebra k K] [Algebra k₁ k₂] [Algebra k₁ K] [Algebra k₂ K]
    [IsScalarTower k k₁ k₂] [IsScalarTower k k₂ K] [IsScalarTower k k₁ K]
    [IsScalarTower k₁ k₂ K] :
    baseChangeStageMap (j := j) (π := π) k₂ K ≫ baseChangeStageMap (j := j) (π := π) k₁ k₂ =
      baseChangeStageMap (j := j) (π := π) k₁ K := by
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeStageMap_fst, baseChangeStageMap_fst, baseChangeStageMap_fst]
  · rw [Category.assoc, baseChangeStageMap_snd, baseChangeStageMap_snd_assoc,
      baseChangeStageMap_snd, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun x => (IsScalarTower.algebraMap_apply k₁ k₂ K x).symm)

@[reassoc (attr := simp)] theorem famSpread_fst (k₁ K : Type u) [Field k₁] [Field K]
    [Algebra k k₁] [Algebra k K] [Algebra k₁ K] [IsScalarTower k k₁ K] (Rr R : Type u)
    [CommRing Rr] [CommRing R] [Algebra k₁ Rr] [Algebra K R] (φ : Rr →+* R)
    (hφ : φ.comp (algebraMap k₁ Rr) = (algebraMap K R).comp (algebraMap k₁ K)) :
    famSpread (j := j) (π := π) k₁ K Rr R φ hφ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ baseChangeStageMap (j := j) (π := π) k₁ K := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem famSpread_snd (k₁ K : Type u) [Field k₁] [Field K]
    [Algebra k k₁] [Algebra k K] [Algebra k₁ K] [IsScalarTower k k₁ K] (Rr R : Type u)
    [CommRing Rr] [CommRing R] [Algebra k₁ Rr] [Algebra K R] (φ : Rr →+* R)
    (hφ : φ.comp (algebraMap k₁ Rr) = (algebraMap K R).comp (algebraMap k₁ K)) :
    famSpread (j := j) (π := π) k₁ K Rr R φ hφ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ) := pullback.lift_snd _ _ _

theorem famSpread_congr (k₁ K : Type u) [Field k₁] [Field K] [Algebra k k₁] [Algebra k K]
    [Algebra k₁ K] [IsScalarTower k k₁ K] (Rr R : Type u) [CommRing Rr] [CommRing R]
    [Algebra k₁ Rr] [Algebra K R] (φ ψ : Rr →+* R)
    (hφ : φ.comp (algebraMap k₁ Rr) = (algebraMap K R).comp (algebraMap k₁ K))
    (hψ : ψ.comp (algebraMap k₁ Rr) = (algebraMap K R).comp (algebraMap k₁ K)) (h : φ = ψ) :
    famSpread (j := j) (π := π) k₁ K Rr R φ hφ = famSpread (j := j) (π := π) k₁ K Rr R ψ hψ := by
  subst h; rfl

theorem famSpread_comp (k₁ k₂ K : Type u) [Field k₁] [Field k₂] [Field K]
    [Algebra k k₁] [Algebra k k₂] [Algebra k K] [Algebra k₁ k₂] [Algebra k₁ K] [Algebra k₂ K]
    [IsScalarTower k k₁ k₂] [IsScalarTower k k₂ K] [IsScalarTower k k₁ K]
    [IsScalarTower k₁ k₂ K] (Rr Rr' R : Type u) [CommRing Rr] [CommRing Rr'] [CommRing R]
    [Algebra k₁ Rr] [Algebra k₂ Rr'] [Algebra K R] (φ₀ : Rr →+* Rr') (φ' : Rr' →+* R)
    (hφ₀ : φ₀.comp (algebraMap k₁ Rr) = (algebraMap k₂ Rr').comp (algebraMap k₁ k₂))
    (hφ' : φ'.comp (algebraMap k₂ Rr') = (algebraMap K R).comp (algebraMap k₂ K))
    (hφ : (φ'.comp φ₀).comp (algebraMap k₁ Rr) = (algebraMap K R).comp (algebraMap k₁ K)) :
    famSpread (j := j) (π := π) k₂ K Rr' R φ' hφ' ≫ famSpread (j := j) (π := π) k₁ k₂ Rr Rr' φ₀ hφ₀ =
      famSpread (j := j) (π := π) k₁ K Rr R (φ'.comp φ₀) hφ := by
  apply pullback.hom_ext
  · rw [Category.assoc, famSpread_fst, famSpread_fst, famSpread_fst_assoc,
      baseChangeStageMap_comp]
  · rw [Category.assoc, famSpread_snd, famSpread_snd_assoc, famSpread_snd, ← Spec.map_comp]
    rfl

theorem famScheme_qcqs (h : Setting k U T j π) (k₁ Rr : Type u) [Field k₁] [Algebra k k₁]
    [CommRing Rr] [Algebra k₁ Rr] :
    CompactSpace (famScheme (j := j) k₁ Rr π) ∧ QuasiSeparatedSpace (famScheme (j := j) k₁ Rr π) := by
  haveI := h.isOpenImmersion
  haveI := h.compactSpace_T
  haveI := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated (π ≫ j ≫ P1.toSpec k) := by
    haveI : IsSeparated (P1.toSpec k) := inferInstance
    infer_instance
  haveI : QuasiCompact (π ≫ j ≫ P1.toSpec k) := inferInstance
  haveI : QuasiSeparated (π ≫ j ≫ P1.toSpec k) := IsSeparated.instQuasiSeparated _
  haveI : QuasiCompact (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k k₁)) := inferInstance
  haveI : QuasiSeparated (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k k₁)) := inferInstance
  haveI : QuasiCompact (pullback.snd (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k k₁))
      (Spec.map (CommRingCat.ofHom (algebraMap k₁ Rr)))) := inferInstance
  haveI : QuasiSeparated (pullback.snd (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k k₁))
      (Spec.map (CommRingCat.ofHom (algebraMap k₁ Rr)))) := inferInstance
  exact ⟨(AlgebraicGeometry.quasiCompact_iff_compactSpace (pullback.snd
      (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k k₁))
      (Spec.map (CommRingCat.ofHom (algebraMap k₁ Rr))))).1 inferInstance,
    (AlgebraicGeometry.quasiSeparated_iff_quasiSeparatedSpace (pullback.snd
      (pullback.snd (π ≫ j ≫ P1.toSpec k) (specExt k k₁))
      (Spec.map (CommRingCat.ofHom (algebraMap k₁ Rr))))).1 inferInstance⟩

end Helpers


theorem fg_restrictScalars {k K : Type u} [Field k] [Field K] [Algebra k K]
    (k1 : IntermediateField k K) (h1 : k1.FG) (k2 : IntermediateField k1 K) (h2 : k2.FG) :
    (k2.restrictScalars k).FG := by
  classical
  obtain ⟨s, rfl⟩ := h1
  obtain ⟨t, ht⟩ := h2
  refine ⟨s ∪ t, ?_⟩
  rw [Finset.coe_union, ← IntermediateField.adjoin_adjoin_left, ht]

theorem le_restrictScalars {k K : Type u} [Field k] [Field K] [Algebra k K]
    (k1 : IntermediateField k K) (k2 : IntermediateField k1 K) : k1 ≤ k2.restrictScalars k :=
  fun x hx => k2.algebraMap_mem ⟨x, hx⟩

section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- Categorical bookkeeping for the Picard pullbacks in `exists_spread_pts`. -/
theorem pic_chain_aux {A B C D : Scheme.{u}} (F : A ⟶ B) (g : B ⟶ C) (i : A ⟶ D) (t : D ⟶ C)
    (hsq : F ≫ g = i ≫ t) (L0 : C.picardGroup) (L : A.picardGroup) (i' : D ⟶ A)
    (hi : i ≫ i' = 𝟙 A) (h : pullbackPicardHom t L0 = pullbackPicardHom i' L) :
    pullbackPicardHom F (pullbackPicardHom g L0) = L := by
  rw [← pullbackPicardHom_comp_apply, hsq, pullbackPicardHom_comp_apply, h,
    ← pullbackPicardHom_comp_apply, hi, pullbackPicardHom_id]
  rfl

-- whole-declaration whnf over pullback/Over terms exceeds the default 200000; 300000 suffices
set_option maxHeartbeats 1000000 in
/-- **Spreading out with `k₁`-rational points.**  `K = K̄ ⊇ k`; `R` a smooth finitely generated
`K`-domain with finitely many `K`-points `ws i`, and `𝓛` an invertible sheaf on `T_K ×_K Spec R`
(`T` the total space of the `Setting`).  There are a finitely generated subfield `k₀ ≤ k₁ ⊆ K`, a
smooth geometrically integral `k₁`-domain `Rr` with `K ⊗_{k₁} Rr ≅ R`, `k₁`-rational points
`w₀ i : Rr → k₁` inducing the `ws i`, and an invertible sheaf `𝓛₀` on `T_{k₁} ×_{k₁} Spec Rr`
with `𝓛₀|_K = 𝓛` (pullback along `famSpread`). -/
theorem exists_spread_pts [CharZero k] (h : Setting k U T j π) (K : Type u) [Field K]
    [IsAlgClosed K] [Algebra k K]
    (R : Type u) [CommRing R] [Algebra K R] [IsDomain R] [Algebra.Smooth K R] {m : ℕ}
    (ws : Fin m → (R →ₐ[K] K)) (𝓛 : (famScheme (j := j) K R π).picardGroup)
    (k₀ : IntermediateField k K) (hk₀ : k₀.FG) :
    ∃ (k₁ : IntermediateField k K) (_ : k₀ ≤ k₁) (_ : k₁.FG) (Rr : Type u) (_ : CommRing Rr)
      (_ : Algebra k₁ Rr) (_ : IsDomain Rr) (_ : Algebra.Smooth k₁ Rr)
      (_ : Algebra.IsGeometricallyIntegral k₁ Rr) (e : K ⊗[k₁] Rr ≃ₐ[K] R)
      (w₀ : Fin m → (Rr →ₐ[k₁] k₁)) (𝓛₀ : (famScheme (j := j) (k₁ : Type u) Rr π).picardGroup),
      (∀ i r, ws i (e (1 ⊗ₜ[k₁] r)) = algebraMap k₁ K (w₀ i r)) ∧
      ∃ (hφ : (e.toRingEquiv.toRingHom.comp
          (Algebra.TensorProduct.includeRight : Rr →ₐ[k₁] K ⊗[k₁] Rr).toRingHom).comp
            (algebraMap k₁ Rr) = (algebraMap K R).comp (algebraMap (k₁ : Type u) K)),
        pullbackPicardHom (famSpread (j := j) (π := π) (k₁ : Type u) K Rr R
          (e.toRingEquiv.toRingHom.comp
            (Algebra.TensorProduct.includeRight : Rr →ₐ[k₁] K ⊗[k₁] Rr).toRingHom) hφ) 𝓛₀ = 𝓛 := by
  classical
  obtain ⟨k1, hk01, hk1, Rr, i1, i2, i3, i4, i5, e, w0, hw0⟩ :=
    exists_spread_algebra_pts ws k₀ hk₀
  obtain ⟨hc, hqs⟩ := famScheme_qcqs h (k1 : Type u) Rr
  haveI := hc
  haveI := hqs
  have hP := famSpread_isPullback (j := j) (π := π) (k1 : Type u) K Rr R e (tens_compat _ _ _ _ e)
  let X0 : Scheme.{u} := famScheme (j := j) (k1 : Type u) Rr π
  let f0 : X0 ⟶ Spec (CommRingCat.of (k1 : Type u)) := famToSpec (j := j) π (k1 : Type u) Rr
  let isoK : famScheme (j := j) K R π ≅ bc X0 f0 K := hP.isoPullback
  let 𝓛' : (bc X0 f0 K).picardGroup := pullbackPicardHom isoK.inv 𝓛
  obtain ⟨k2, hk2, 𝓛0', h𝓛'⟩ := exists_stage_pic X0 f0 K 𝓛'
  haveI hst : IsScalarTower k (k2 : Type u) K := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply k (k1 : Type u) (k2 : Type u) x,
      ← IsScalarTower.algebraMap_apply (k1 : Type u) (k2 : Type u) K,
      ← IsScalarTower.algebraMap_apply k (k1 : Type u) K])
  obtain ⟨hdom, hsm', hgi'⟩ := spread_tower (k₁ := (k1 : Type u)) (k₂ := (k2 : Type u)) (K := K)
    (R := R) (Rr := Rr) e
  have hpts : ∀ i, ∃ w' : ((k2 : Type u) ⊗[(k1 : Type u)] Rr) →ₐ[(k2 : Type u)] (k2 : Type u),
      ∀ r, ws i (towerEquiv (k₂ := (k2 : Type u)) e (1 ⊗ₜ[(k2 : Type u)] r)) =
        algebraMap (k2 : Type u) K (w' r) :=
    fun i => tower_pts e (ws i) (w0 i) (hw0 i)
  choose w0' hw0' using hpts
  let e' : K ⊗[(k2 : Type u)] ((k2 : Type u) ⊗[(k1 : Type u)] Rr) ≃ₐ[K] R :=
    towerEquiv (k₂ := (k2 : Type u)) e
  let φ0 : Rr →+* ((k2 : Type u) ⊗[(k1 : Type u)] Rr) :=
    ((AlgEquiv.refl : (k2 : Type u) ⊗[(k1 : Type u)] Rr ≃ₐ[(k2 : Type u)]
      ((k2 : Type u) ⊗[(k1 : Type u)] Rr)).toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight :
        Rr →ₐ[(k1 : Type u)] (k2 : Type u) ⊗[(k1 : Type u)] Rr).toRingHom)
  have hφ0 := tens_compat (k1 : Type u) (k2 : Type u) Rr ((k2 : Type u) ⊗[(k1 : Type u)] Rr)
    (AlgEquiv.refl)
  have hP2 := famSpread_isPullback (j := j) (π := π) (k1 : Type u) (k2 : Type u) Rr
    ((k2 : Type u) ⊗[(k1 : Type u)] Rr) (AlgEquiv.refl) hφ0
  let iso2 : famScheme (j := j) (k2 : Type u) ((k2 : Type u) ⊗[(k1 : Type u)] Rr) π ≅
      bc X0 f0 k2 := hP2.isoPullback
  let 𝓛0 := pullbackPicardHom iso2.hom 𝓛0'
  let φ' : ((k2 : Type u) ⊗[(k1 : Type u)] Rr) →+* R :=
    e'.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight :
      ((k2 : Type u) ⊗[(k1 : Type u)] Rr) →ₐ[(k2 : Type u)]
        K ⊗[(k2 : Type u)] ((k2 : Type u) ⊗[(k1 : Type u)] Rr)).toRingHom
  have hφ' := tens_compat (k2 : Type u) K ((k2 : Type u) ⊗[(k1 : Type u)] Rr) R e'
  have hφ := tens_compat (k1 : Type u) K Rr R e
  have hφcomp : φ'.comp φ0 = e.toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : Rr →ₐ[(k1 : Type u)] K ⊗[(k1 : Type u)] Rr).toRingHom := by
    ext r
    exact towerEquiv_apply (k₂ := (k2 : Type u)) e r
  have hφ'' : (φ'.comp φ0).comp (algebraMap (k1 : Type u) Rr) =
      (algebraMap K R).comp (algebraMap (k1 : Type u) K) := by rw [hφcomp]; exact hφ
  have hcomp := famSpread_comp (j := j) (π := π) (k1 : Type u) (k2 : Type u) K Rr
    ((k2 : Type u) ⊗[(k1 : Type u)] Rr) R φ0 φ' hφ0 hφ' hφ''
  rw [famSpread_congr (j := j) (π := π) (k1 : Type u) K Rr R _ _ hφ'' hφ hφcomp] at hcomp
  have hP3 := famSpread_isPullback (j := j) (π := π) (k2 : Type u) K
    ((k2 : Type u) ⊗[(k1 : Type u)] Rr) R e' hφ'
  have hsq : famSpread (j := j) (π := π) (k2 : Type u) K ((k2 : Type u) ⊗[(k1 : Type u)] Rr) R φ' hφ' ≫
      iso2.hom = isoK.hom ≫ bcTower X0 f0 k2 K := by
    have e1 : iso2.hom ≫ pullback.fst _ _ = famSpread (j := j) (π := π) (k1 : Type u)
        (k2 : Type u) Rr ((k2 : Type u) ⊗[(k1 : Type u)] Rr) φ0 hφ0 := hP2.isoPullback_hom_fst
    have e2 : isoK.hom ≫ pullback.fst _ _ = famSpread (j := j) (π := π) (k1 : Type u) K Rr R
        (e.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight :
          Rr →ₐ[(k1 : Type u)] K ⊗[(k1 : Type u)] Rr).toRingHom) hφ := hP.isoPullback_hom_fst
    have e3 : iso2.hom ≫ pullback.snd _ _ = famToSpec (j := j) π (k2 : Type u)
        ((k2 : Type u) ⊗[(k1 : Type u)] Rr) := hP2.isoPullback_hom_snd
    have e4 : isoK.hom ≫ pullback.snd _ _ = famToSpec (j := j) π K R := hP.isoPullback_hom_snd
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, e1, bcTower_fst, e2, hcomp]
    · simp only [Category.assoc]
      rw [e3, bcTower_snd, ← Category.assoc isoK.hom, e4]
      exact hP3.w
  have hfinal : pullbackPicardHom (famSpread (j := j) (π := π) (k2 : Type u) K
      ((k2 : Type u) ⊗[(k1 : Type u)] Rr) R φ' hφ') 𝓛0 = 𝓛 := by
    exact pic_chain_aux _ _ _ _ hsq 𝓛0' 𝓛 isoK.inv isoK.hom_inv_id h𝓛'
  letI : Algebra (k2.restrictScalars k : IntermediateField k K) ((k2 : Type u) ⊗[(k1 : Type u)] Rr) :=
    inferInstanceAs (Algebra (k2 : Type u) ((k2 : Type u) ⊗[(k1 : Type u)] Rr))
  refine ⟨k2.restrictScalars k, hk01.trans (le_restrictScalars k1 k2),
    fg_restrictScalars k1 hk1 k2 hk2, (k2 : Type u) ⊗[(k1 : Type u)] Rr, inferInstance, this,
    hdom, hsm', hgi', e', w0', 𝓛0, hw0', hφ', hfinal⟩

end Main

end KLOS.Descent.Glue

end
