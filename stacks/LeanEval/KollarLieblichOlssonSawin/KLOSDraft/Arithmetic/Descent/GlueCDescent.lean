module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB2fg

set_option maxSynthPendingDepth 3

/-!
# G3glue-C: base change of the test ring `testRing k₁ Rr₀ → testRing K Rr` and degree descent
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Neron.Spec.R2
  KLOS.Descent

universe u

namespace KLOS.Descent.Glue

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f : k[X]} {c : Chart (j ≫ P1.toSpec k) f}

theorem mem_picDegZero_fibreMap' {S L : Type u} [CommRing S] [Field L]
    (ψ : Localization.Away f →+* S) {x : (relFibre c π ψ).picardGroup} (hx : x ∈ famDegZero c π ψ)
    (θ : S →+* L) (ψ' : Localization.Away f →+* L) (hψ : θ.comp ψ = ψ') :
    pullbackPicardHom (fibreMap' c π ψ θ ψ' hψ) x ∈ picDegZero (relπ c π ψ') := by
  subst hψ
  exact mem_picDegZero_of_famDegZero' c π ψ hx θ


section BaseChange

variable {f : k[X]} (k₁ K : Type u) [Field k₁] [Field K] [Algebra k k₁]
  [Algebra k K] [Algebra k₁ K] [IsScalarTower k k₁ K]
  (Rr₀ Rr : Type u) [CommRing Rr₀] [CommRing Rr] [Algebra k₁ Rr₀] [Algebra K Rr]

/-- the ring map `(k₁⊗A')⊗_{k₁}Rr₀ → (K⊗A')⊗_K Rr`. -/
def testMap (φ : Rr₀ →+* Rr)
    (hφ : φ.comp (algebraMap k₁ Rr₀) = (algebraMap K Rr).comp (algebraMap k₁ K)) :
    testRing (f := f) k₁ Rr₀ →+* testRing (f := f) K Rr := by
  let T := testRing (f := f) K Rr
  let f1 : (k₁ ⊗[k] Localization.Away f) →ₐ[k₁] T :=
    Algebra.TensorProduct.lift (R := k) (S := k₁) (Algebra.ofId k₁ T)
      ((IsScalarTower.toAlgHom k (K ⊗[k] Localization.Away f) T).comp
        (Algebra.TensorProduct.includeRight : Localization.Away f →ₐ[k] K ⊗[k] Localization.Away f))
      (fun _ _ => Commute.all _ _)
  let f2 : Rr₀ →ₐ[k₁] T :=
    { (Algebra.TensorProduct.includeRight : Rr →ₐ[K] (K ⊗[k] Localization.Away f) ⊗[K] Rr).toRingHom.comp φ with
      commutes' := fun r => by
        show Algebra.TensorProduct.includeRight (φ (algebraMap k₁ Rr₀ r)) = algebraMap k₁ T r
        rw [show φ (algebraMap k₁ Rr₀ r) = algebraMap K Rr (algebraMap k₁ K r) from
          RingHom.congr_fun hφ r]
        rw [(Algebra.TensorProduct.includeRight (R := K) (A := K ⊗[k] Localization.Away f)
          (B := Rr)).commutes, ← IsScalarTower.algebraMap_apply k₁ K T] }
  exact (Algebra.TensorProduct.lift f1 f2 (fun _ _ => Commute.all _ _)).toRingHom

variable (φ : Rr₀ →+* Rr)
    (hφ : φ.comp (algebraMap k₁ Rr₀) = (algebraMap K Rr).comp (algebraMap k₁ K))

theorem testMap_comp_psiS :
    (testMap (f := f) k₁ K Rr₀ Rr φ hφ).comp (psiS (f := f) k₁ Rr₀) = psiS (f := f) K Rr := by
  ext x
  simp [testMap, psiS, incA]

theorem rhoS_testMap (ρ₀ : Rr₀ →ₐ[k₁] k₁) (ρ : Rr →ₐ[K] K)
    (hρ : ∀ r, ρ (φ r) = algebraMap k₁ K (ρ₀ r)) :
    (rhoS (f := f) K Rr ρ).toRingHom.comp (testMap (f := f) k₁ K Rr₀ Rr φ hφ) =
      (mapT f (IsScalarTower.toAlgHom k k₁ K)).toRingHom.comp
        (rhoS (f := f) k₁ Rr₀ ρ₀).toRingHom := by
  refine RingHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a r =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [testMap, rhoS, mapT, hρ]
    | add a a' ha ha' =>
      rw [add_tmul]
      have := congrArg₂ (· + ·) ha ha'
      simpa only [RingHom.comp_apply, map_add] using this
  | add x y hx hy =>
    have := congrArg₂ (· + ·) hx hy
    simpa only [RingHom.comp_apply, map_add] using this

section Slice

theorem slice_famSpread (ρ₀ : Rr₀ →ₐ[k₁] k₁) (ρ : Rr →ₐ[K] K)
    (hρ : ρ.toRingHom.comp φ = (algebraMap k₁ K).comp ρ₀.toRingHom) :
    sliceAt (j := j) K Rr π ρ ≫ famSpread (j := j) (π := π) k₁ K Rr₀ Rr φ hφ =
      baseChangeStageMap (j := j) (π := π) k₁ K ≫ sliceAt (j := j) k₁ Rr₀ π ρ₀ := by
  refine CategoryTheory.Limits.pullback.hom_ext ?_ ?_
  · simp only [famSpread, Category.assoc, CategoryTheory.Limits.pullback.lift_fst]
    rw [sliceAt_fst_assoc, sliceAt_fst, Category.comp_id]
  · simp only [famSpread, Category.assoc, CategoryTheory.Limits.pullback.lift_snd, sliceAt_snd_assoc,
      baseChangeStageMap_snd_assoc, sliceAt_snd]
    rw [← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun x => RingHom.congr_fun hρ x)
end Slice

@[reassoc (attr := simp)] theorem baseChangeStageMap_fst' :
    baseChangeStageMap (j := j) (π := π) k₁ K ≫ pullback.fst (π ≫ j ≫ P1.toSpec k) (specExt k k₁) =
      pullback.fst _ _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem famSpread_fst' :
    famSpread (j := j) (π := π) k₁ K Rr₀ Rr φ hφ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ baseChangeStageMap k₁ K := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem famSpread_snd' :
    famSpread (j := j) (π := π) k₁ K Rr₀ Rr φ hφ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom φ) := pullback.lift_snd _ _ _

theorem testMap_includeRight (r : Rr₀) :
    testMap (f := f) k₁ K Rr₀ Rr φ hφ (Algebra.TensorProduct.includeRight r) =
      Algebra.TensorProduct.includeRight (φ r) := by
  simp [testMap]

theorem testMap_algebraMap (x : k₁) :
    testMap (f := f) k₁ K Rr₀ Rr φ hφ (algebraMap k₁ (testRing (f := f) k₁ Rr₀) x) =
      algebraMap K (testRing (f := f) K Rr) (algebraMap k₁ K x) := by
  simp only [testMap]
  exact (AlgHom.commutes _ x).trans (IsScalarTower.algebraMap_apply k₁ K (testRing (f := f) K Rr) x)

theorem key_square (c : Chart (j ≫ P1.toSpec k) f) {L : Type u} [Field L]
    (θ : testRing (f := f) K Rr →+* L) :
    fibreMap' c π (psiS (f := f) k₁ Rr₀) (θ.comp (testMap (f := f) k₁ K Rr₀ Rr φ hφ))
      (θ.comp (psiS (f := f) K Rr)) (by rw [RingHom.comp_assoc, testMap_comp_psiS]) ≫
        famMap (π := π) c k₁ Rr₀ =
    fibreMap' c π (psiS (f := f) K Rr) θ (θ.comp (psiS (f := f) K Rr)) rfl ≫
      famMap (π := π) c K Rr ≫ famSpread (j := j) (π := π) k₁ K Rr₀ Rr φ hφ := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [Category.assoc, famSpread_fst'_assoc, famMap_fst_assoc, toBaseChange_fst_assoc,
      toBaseChange_fst, baseChangeStageMap_fst'_assoc, fibreMap'_fst_assoc, fibreMap'_fst, famMap_fst,
      famSpread_fst', baseChangeStageMap_fst']
  · simp only [Category.assoc, famSpread_fst'_assoc, famMap_fst_assoc, toBaseChange_snd_assoc,
      toBaseChange_snd, baseChangeStageMap_snd_assoc, fibreMap'_snd_assoc, fibreMap'_snd, famMap_fst,
      famSpread_fst', baseChangeStageMap_snd]
    simp only [← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact congrArg θ (testMap_algebraMap (f := f) k₁ K Rr₀ Rr φ hφ x)
  · simp only [Category.assoc, famSpread_snd'_assoc, famSpread_snd', famMap_snd_assoc, famMap_snd,
      fibreMap'_snd_assoc, fibreMap'_snd]
    simp only [← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact congrArg θ (testMap_includeRight (f := f) k₁ K Rr₀ Rr φ hφ x)


theorem famDegZero_descent [IsDomain (Localization.Away f)] (hs : Setting k U T j π)
    (c : Chart (j ≫ P1.toSpec k) f)
    [IsDomain (testRing (f := f) k₁ Rr₀)] [IsDomain (testRing (f := f) K Rr)]
    (𝓛₀ : (famScheme (j := j) k₁ Rr₀ π).picardGroup) (𝓛 : (famScheme (j := j) K Rr π).picardGroup)
    (hpb : pullbackPicardHom (famSpread (j := j) (π := π) k₁ K Rr₀ Rr φ hφ) 𝓛₀ = 𝓛)
    (hdeg : pullbackPicardHom (famMap (π := π) c K Rr) 𝓛 ∈ famDegZero c π (psiS (f := f) K Rr)) :
    pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀ ∈ famDegZero c π (psiS (f := f) k₁ Rr₀) := by
  haveI : PreconnectedSpace (Spec (CommRingCat.of (testRing (f := f) k₁ Rr₀))) :=
    preconnected_spec_of_isDomain _
  let a : testRing (f := f) K Rr →+* FractionRing (testRing (f := f) K Rr) := algebraMap _ _
  have hψ : (a.comp (testMap (f := f) k₁ K Rr₀ Rr φ hφ)).comp (psiS (f := f) k₁ Rr₀) =
      a.comp (psiS (f := f) K Rr) := by
    rw [RingHom.comp_assoc, testMap_comp_psiS]
  refine mem_famDegZero_of_connected hs c (psiS (f := f) k₁ Rr₀) _
    (a.comp (testMap (f := f) k₁ K Rr₀ Rr φ hφ)) (a.comp (psiS (f := f) K Rr)) hψ ?_
  have hm := mem_picDegZero_fibreMap' (c := c) (π := π) (psiS (f := f) K Rr) hdeg a
    (a.comp (psiS (f := f) K Rr)) rfl
  have key := key_square (π := π) k₁ K Rr₀ Rr φ hφ c a
  have eq : pullbackPicardHom (fibreMap' c π (psiS (f := f) k₁ Rr₀)
        (a.comp (testMap (f := f) k₁ K Rr₀ Rr φ hφ)) (a.comp (psiS (f := f) K Rr)) hψ)
      (pullbackPicardHom (famMap (π := π) c k₁ Rr₀) 𝓛₀) =
      pullbackPicardHom (fibreMap' c π (psiS (f := f) K Rr) a (a.comp (psiS (f := f) K Rr)) rfl)
        (pullbackPicardHom (famMap (π := π) c K Rr) 𝓛) := by
    refine (pullbackPicardHom_comp_apply _ _ 𝓛₀).symm.trans ?_
    refine (congrArg (fun m => pullbackPicardHom m 𝓛₀) key).trans ?_
    refine (pullbackPicardHom_comp_apply _ _ 𝓛₀).trans ?_
    refine congrArg (pullbackPicardHom _) ((pullbackPicardHom_comp_apply _ _ 𝓛₀).trans ?_)
    exact congrArg (pullbackPicardHom _) hpb
  rw [eq]
  exact hm

end BaseChange

end KLOS.Descent.Glue

end
